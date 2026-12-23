import LeanPauliDerivation

/-! A spin direction determined by the input alone, in the cubical axis order. -/
noncomputable section
namespace C19Born.Angles
open C19Pauli LeanDirac C19Heisenberg
open Complex (I)


/-- A positive spin eigenstate in the actual two-channel block. -/
def Aligned (a : Direction) (v : UniformCell2) : Prop :=
  ∀ j, block a v j = v j / 2

abbrev size := uniformCell2Density

theorem size_pos {v : UniformCell2} (hv : v ≠ 0) : 0 < uniformCell2Density v := by
  rw [uniformCell2Density, Fin.sum_univ_two]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have h : 0 < Complex.normSq (v j) := Complex.normSq_pos.mpr hj
  fin_cases j
  · exact add_pos_of_pos_of_nonneg h (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) h

/-- The first generator has diagonal entries -1/2,+1/2. -/
def axis (v : UniformCell2) : Direction :=
  ⟨(Complex.normSq (v 1) - Complex.normSq (v 0)) / uniformCell2Density v,
    2 * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) / uniformCell2Density v,
    2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) / uniformCell2Density v⟩

theorem axis_unit_of_input {v : UniformCell2} (hv : v ≠ 0) :
    (axis v).dot (axis v) = 1 := by
  have hn := (size_pos hv).ne'
  unfold Direction.dot axis
  field_simp
  simp only [uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply]
  ring

theorem axis_aligned {v : UniformCell2} (hv : v ≠ 0) : Aligned (axis v) v := by
  have hn := (size_pos hv).ne'
  intro j
  fin_cases j <;> apply Complex.ext <;>
    simp [block, axis, Complex.mul_re, Complex.mul_im] <;> field_simp <;>
    simp only [uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply] <;> ring

/-- The two charts cover the entire sphere, including the exceptional pole.
The analyzer is absent from the construction. -/
theorem realize (a : Direction) (ha : a.dot a = 1) :
    ∃ v : UniformCell2, v ≠ 0 ∧ Aligned a v := by
  unfold Direction.dot at ha
  by_cases hx : 1 + a.x = 0
  · have ex : a.x = -1 := by linarith
    have ey : a.y = 0 := by rw [ex] at ha; nlinarith [sq_nonneg a.z]
    have ez : a.z = 0 := by rw [ex] at ha; nlinarith [sq_nonneg a.y]
    refine ⟨C19Pauli.basis 0, ?_, ?_⟩
    · intro e
      simpa [C19Pauli.basis] using congrFun e 0
    · intro j
      fin_cases j <;> norm_num [C19Pauli.basis, block, ex, ey, ez]
  · let v : UniformCell2 := fun j => if j = 0 then a.z - I*a.y else 1 + (a.x : ℂ)
    refine ⟨v, ?_, ?_⟩
    · intro e
      have ht := congrArg Complex.re (congrFun e 1)
      exact hx (by simpa [v] using ht)
    · intro j
      fin_cases j <;> apply Complex.ext <;> simp [block, v, Complex.mul_re, Complex.mul_im] <;>
        first | ring1 | nlinarith

end C19Born.Angles
