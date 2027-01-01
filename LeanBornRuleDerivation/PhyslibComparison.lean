/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanBornRuleDerivation.ActionWeights
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.OrthonormalMeasurement
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Comparison with an independent finite projective measurement

Use the actual complex input amplitudes of the action readout as a normalized
two-dimensional vector, and the independent PhyslibAlpha projective
measurement in its orthonormal coordinate basis. The native cubical first
spin axis corresponds to the minus conventional Z axis: label zero is the
negative native outcome and label one the positive native outcome. The
external expected probabilities equal the independently evaluated action
charge fractions under this stated preparation.

This compares mathematical weights. It does not assume or derive a physical
sample distribution, exclusive detector records or observed frequencies.
-/

@[expose] public section
noncomputable section
namespace C19Born.PhyslibComparison
open LeanDirac C19Pauli C19Born.Angles
open scoped ComplexConjugate InnerProductSpace ComplexOrder
open PhyslibAlpha.ProbabilisticTheory
open MeasureTheory

abbrev Carrier := EuclideanSpace ℂ (Fin 2)

def readInput (v : UniformCell2) : Carrier := WithLp.toLp 2 v

theorem read_norm_sq (v : UniformCell2) :
    ‖readInput v‖ ^ 2 = uniformCell2Density v := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ j : Fin 2, ‖v j‖ ^ 2 = _
  simp only [Complex.sq_norm, uniformCell2Density]

theorem unitInput (v : UniformCell2) (hv : uniformCell2Density v = 1) :
    ‖readInput v‖ = 1 := by
  have h := read_norm_sq v
  rw [hv] at h
  nlinarith [norm_nonneg (readInput v)]

theorem nonzero_input (v : UniformCell2) (hv : uniformCell2Density v = 1) :
    v ≠ 0 := by
  intro hz
  subst v
  simp [uniformCell2Density] at hv

def coordinateBasis (j : Fin 2) : Carrier := EuclideanSpace.single j 1

theorem orthonormal_coordinates : Orthonormal ℂ coordinateBasis :=
  EuclideanSpace.orthonormal_single

theorem coordinate_inner (v : UniformCell2) (j : Fin 2) :
    ⟪coordinateBasis j, readInput v⟫_ℂ = v j := by
  rw [coordinateBasis, EuclideanSpace.inner_single_left]
  simp [readInput]

/-- Actual PhyslibAlpha measurement in a complete orthonormal basis. -/
def coordinateMeasurement :=
  Measurement.ofOrthonormal orthonormal_coordinates (0 : Fin 2)

/-- The expected event probability of the imported measurement in the
actual normalized complex input. No probabilities are chosen by hand. -/
def importedProbability (v : UniformCell2) (hv : uniformCell2Density v = 1)
    (j : Fin 2) : ℝ :=
  UnitalPositiveLinearMap.expectation (UnitalPositiveLinearMap.ofVec (unitInput v hv))
    (coordinateMeasurement {j} (measurableSet_singleton j))

theorem imported_probability_eq (v : UniformCell2) (hv : uniformCell2Density v = 1)
    (j : Fin 2) : importedProbability v hv j = Complex.normSq (v j) := by
  unfold importedProbability coordinateMeasurement
  rw [Measurement.expectation_ofOrthonormal_singleton
    orthonormal_coordinates (0 : Fin 2) (unitInput v hv) j]
  simp only [coordinate_inner, Complex.sq_norm]
  change _ + (if j = 0 then 1 - uniformCell2Density v else 0) = _
  rw [hv, sub_self]
  simp

/-- Coordinate label zero is the lower native spin outcome on axis zero. -/
def nativeSign (j : Fin 2) : ℝ := if j = 0 then -1 else 1

theorem projected_density_eq (v : UniformCell2) (j : Fin 2) :
    uniformCell2Density (filter2 (axisDir 0) (nativeSign j) v) =
      Complex.normSq (v j) := by
  fin_cases j <;>
    simp [nativeSign, uniformCell2Density, filter2, block, axisDir, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Exact agreement between the external Born probability and the ratio
of independently computed charges from the reciprocal native action. -/
theorem imported_born_weights (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : uniformCell2Density v = 1) (j : Fin 2) :
    importedProbability v hv j =
      componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) := by
  have hz := nonzero_input v hv
  rw [component_ratio L hz, ← (agreement L hz (axisDir 0) (nativeSign j) false).2,
    hv, div_one, projected_density_eq, imported_probability_eq]

/-- The actual two external expected probabilities sum to one because
the entire transverse source norm is present in the imported state. -/
theorem complete_probability_mass (v : UniformCell2) (hv : uniformCell2Density v = 1) :
    ∑ j : Fin 2, importedProbability v hv j = 1 := by
  simp_rw [imported_probability_eq v hv]
  exact hv

/-- Concrete unequal nonzero amplitudes in the actual input, not amplitudes
reconstructed from probabilities. -/
def unequalInput : UniformCell2 := ![(3 / 5 : ℂ), (4 / 5 : ℂ)]

theorem unequal_unit : uniformCell2Density unequalInput = 1 := by
  norm_num [unequalInput, uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.div_re, Complex.div_im]

theorem unequal_independent_weights (L : ℕ) [NeZero L] :
    importedProbability unequalInput unequal_unit 0 = 9 / 25 ∧
    importedProbability unequalInput unequal_unit 1 = 16 / 25 ∧
    componentCharge L unequalInput (axisDir 0) (-1) / actionCharge (rest L unequalInput) =
      9 / 25 ∧
    componentCharge L unequalInput (axisDir 0) 1 / actionCharge (rest L unequalInput) =
      16 / 25 := by
  have h0 := imported_born_weights L unequalInput unequal_unit 0
  have h1 := imported_born_weights L unequalInput unequal_unit 1
  have p0 : importedProbability unequalInput unequal_unit 0 = 9 / 25 := by
    rw [imported_probability_eq]
    norm_num [unequalInput, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have p1 : importedProbability unequalInput unequal_unit 1 = 16 / 25 := by
    rw [imported_probability_eq]
    norm_num [unequalInput, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  exact ⟨p0,p1,by simpa [nativeSign] using h0.symm.trans p0,
    by simpa [nativeSign] using h1.symm.trans p1⟩

end C19Born.PhyslibComparison
