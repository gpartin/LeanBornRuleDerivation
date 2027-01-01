/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanBornRuleDerivation.ActionWeights
import TauCeti.Analysis.InnerProductSpace.Projectivization

/-! The actual nonzero rest transverse amplitudes define a ray in an
independent Hilbert-space projectivization. Compare its coordinate-ray
transition probabilities with the component-to-total charges evaluated
from the unchanged action. This is a mathematical weight identity, not a
physical detector-frequency or exclusive-record theorem. -/

noncomputable section
namespace C19Born.TauCetiComparison
open LeanDirac C19Pauli C19Born.Angles
open scoped InnerProductSpace LinearAlgebra.Projectivization

abbrev Carrier := EuclideanSpace ℂ (Fin 2)

def readInput (v : UniformCell2) : Carrier := WithLp.toLp 2 v

theorem read_norm_sq (v : UniformCell2) :
    ‖readInput v‖ ^ 2 = uniformCell2Density v := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ j : Fin 2, ‖v j‖ ^ 2 = _
  simp only [Complex.sq_norm, uniformCell2Density]

theorem read_nonzero {v : UniformCell2} (hv : v ≠ 0) : readInput v ≠ 0 := by
  intro h
  apply hv
  funext j
  have hj := congrArg (fun w : Carrier => w j) h
  simpa [readInput] using hj

def coordinateBasis (j : Fin 2) : Carrier := EuclideanSpace.single j 1

theorem orthonormal_coordinates : Orthonormal ℂ coordinateBasis :=
  EuclideanSpace.orthonormal_single

theorem coordinate_norm (j : Fin 2) : ‖coordinateBasis j‖ = 1 :=
  orthonormal_coordinates.norm_eq_one j

theorem coordinate_nonzero (j : Fin 2) : coordinateBasis j ≠ 0 := by
  intro h
  have hn := coordinate_norm j
  rw [h, norm_zero] at hn
  norm_num at hn

theorem coordinate_inner (v : UniformCell2) (j : Fin 2) :
    ⟪coordinateBasis j, readInput v⟫_ℂ = v j := by
  rw [coordinateBasis, EuclideanSpace.inner_single_left]
  simp [readInput]

def sourceRay (v : UniformCell2) (hv : v ≠ 0) : P ℂ Carrier :=
  Projectivization.mk ℂ (readInput v) (read_nonzero hv)

def coordinateRay (j : Fin 2) : P ℂ Carrier :=
  Projectivization.mk ℂ (coordinateBasis j) (coordinate_nonzero j)

def importedProbability (v : UniformCell2) (hv : v ≠ 0) (j : Fin 2) : ℝ :=
  (coordinateRay j).rayTransitionProbability (sourceRay v hv)

theorem imported_probability_eq (v : UniformCell2) (hv : v ≠ 0) (j : Fin 2) :
    importedProbability v hv j = Complex.normSq (v j) / uniformCell2Density v := by
  unfold importedProbability coordinateRay sourceRay
  rw [Projectivization.rayTransitionProbability_mk, coordinate_inner,
    coordinate_norm, read_norm_sq, Complex.sq_norm, one_pow, one_mul]

/-- Coordinate label zero is the negative native spin on the first cube axis. -/
def nativeSign (j : Fin 2) : ℝ := if j = 0 then -1 else 1

theorem projected_density_eq (v : UniformCell2) (j : Fin 2) :
    uniformCell2Density (filter2 (axisDir 0) (nativeSign j) v) =
      Complex.normSq (v j) := by
  fin_cases j <;>
    simp [nativeSign, uniformCell2Density, filter2, block, axisDir, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- For arbitrary nonzero amplitudes, the native action charge fraction is
the independent ray transition probability, without normalizing the input
by hand or choosing a probability as input. -/
theorem native_charge_to_ray (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) =
      importedProbability v hv j := by
  have hp : 0 < energy (0 : PeriodicCubicMomentum L) := shell_pos _
  rw [componentCharge, charge_at_rest, charge_at_rest, mul_div_mul_left _ _ hp.ne',
    projected_density_eq, imported_probability_eq]

theorem positive_source_density (v : UniformCell2) (hv : v ≠ 0) :
    0 < uniformCell2Density v := by
  rw [← read_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (read_nonzero hv)) _

/-- Both native channel charges exhaust the source charge: the imported
probabilities cover the complete actual two-dimensional input. -/
theorem complete_probability_mass (v : UniformCell2) (hv : v ≠ 0) :
    ∑ j : Fin 2, importedProbability v hv j = 1 := by
  simp_rw [imported_probability_eq v hv]
  rw [← Finset.sum_div]
  change uniformCell2Density v / uniformCell2Density v = 1
  exact div_self (positive_source_density v hv).ne'

theorem native_charge_range (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    0 ≤ componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) ∧
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) ≤ 1 := by
  rw [native_charge_to_ray L v hv]
  exact ⟨Projectivization.rayTransitionProbability_nonneg _ _,
    Projectivization.rayTransitionProbability_le_one _ _⟩

/-- Zero native charge fraction is exactly orthogonality to the selected
coordinate line, not a postulated exclusive detector event. -/
theorem native_charge_zero_iff (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) = 0 ↔
      v j = 0 := by
  rw [native_charge_to_ray L v hv]
  unfold importedProbability coordinateRay sourceRay
  rw [Projectivization.rayTransitionProbability_mk_eq_zero_iff, coordinate_inner]

theorem native_charge_one_iff (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) = 1 ↔
      coordinateRay j = sourceRay v hv := by
  rw [native_charge_to_ray L v hv]
  exact Projectivization.rayTransitionProbability_eq_one_iff

def unequalInput : UniformCell2 := ![(3 : ℂ), (4 : ℂ)]

theorem unequal_nonzero : unequalInput ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [unequalInput] at hh

theorem unequal_density : uniformCell2Density unequalInput = 25 := by
  norm_num [unequalInput, uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply]

/-- A non-normalized source produces two distinct strictly positive ray
probabilities and the corresponding native action-charge fractions. -/
theorem unequal_native_ray_weights (L : ℕ) [NeZero L] :
    importedProbability unequalInput unequal_nonzero 0 = 9 / 25 ∧
    importedProbability unequalInput unequal_nonzero 1 = 16 / 25 ∧
    componentCharge L unequalInput (axisDir 0) (-1) / actionCharge (rest L unequalInput) =
      9 / 25 ∧
    componentCharge L unequalInput (axisDir 0) 1 / actionCharge (rest L unequalInput) =
      16 / 25 := by
  have h0 := native_charge_to_ray L unequalInput unequal_nonzero 0
  have h1 := native_charge_to_ray L unequalInput unequal_nonzero 1
  have p0 : importedProbability unequalInput unequal_nonzero 0 = 9 / 25 := by
    rw [imported_probability_eq, unequal_density]
    norm_num [unequalInput, Complex.normSq_apply]
  have p1 : importedProbability unequalInput unequal_nonzero 1 = 16 / 25 := by
    rw [imported_probability_eq, unequal_density]
    norm_num [unequalInput, Complex.normSq_apply]
  exact ⟨p0, p1, by simpa [nativeSign] using h0.trans p0,
    by simpa [nativeSign] using h1.trans p1⟩

end C19Born.TauCetiComparison
