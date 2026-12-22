import LeanBornRuleDerivation.Rest

/-! Uniqueness of the preparation axis and both eigencomponents. -/
noncomputable section
namespace C19Born.Angles
open C19Pauli
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate


theorem unique_axis {a : Direction} (ha : a.dot a = 1) {v : UniformCell2}
    (hv : v ≠ 0) (e : Aligned a v) : a = axis v := by
  have hb := axis_unit_of_input hv
  have h := (aligned_share 1 hv ha e a ha 1 (by norm_num)).symm.trans
    (aligned_share 1 hv hb (axis_aligned hv) a ha 1 (by norm_num))
  have same (b : Direction) (hu : b.dot b = 1)
      (hd : (1 + 1 * a.dot a)/2 = (1 + 1 * b.dot a)/2) : a = b := by
    unfold Direction.dot at ha hu hd
    have he : (a.x-b.x)^2 + (a.y-b.y)^2 + (a.z-b.z)^2 = 0 := by linarith
    have hx : a.x-b.x = 0 := by nlinarith [sq_nonneg (a.y-b.y), sq_nonneg (a.z-b.z)]
    have hy : a.y-b.y = 0 := by nlinarith [sq_nonneg (a.x-b.x), sq_nonneg (a.z-b.z)]
    have hz : a.z-b.z = 0 := by nlinarith [sq_nonneg (a.x-b.x), sq_nonneg (a.y-b.y)]
    cases a
    cases b
    exact Direction.mk.injEq .. |>.mpr ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_eq_zero.mp hz⟩
  exact same _ hb h

/-- This specification asks for reconstruction and opposite eigenvalues only. -/
def Split (u : Direction) (v p m : UniformCell2) : Prop :=
  (∀ j, p j + m j = v j) ∧ Aligned u p ∧ ∀ j, block u m j = -(m j / 2)

theorem forced {u : Direction} {v p m : UniformCell2} (h : Split u v p m) :
    p = filter2 u 1 v ∧ m = filter2 u (-1) v := by
  have sum (j) : block u v j = p j / 2 - m j / 2 := by
    rw [← h.2.1 j, sub_eq_add_neg, ← h.2.2 j]
    fin_cases j <;> simp [block, ← h.1] <;> ring
  constructor <;> funext j <;> rw [filter2, sum, ← h.1] <;> push_cast <;> ring

private theorem square (u : Direction) (hu : u.dot u = 1) (v : UniformCell2) (j : Fin 2) :
    block u (block u v) j = v j / 4 := by
  have e : block u (block u v) j = (u.dot u : ℂ) / 4 * v j := by
    fin_cases j <;> apply Complex.ext <;>
      simp [block, Direction.dot, Complex.mul_re, Complex.mul_im] <;> ring
  rw [e,hu]
  push_cast
  ring

theorem unique_split (u : Direction) (hu : u.dot u = 1) (v p m : UniformCell2) :
    Split u v p m ↔ p = filter2 u 1 v ∧ m = filter2 u (-1) v := by
  refine ⟨forced, ?_⟩
  rintro ⟨rfl,rfl⟩
  have lin (r : ℝ) (j : Fin 2) :
      block u (filter2 u r v) j = block u v j / 2 + r * (v j / 4) := by
    rw [← square u hu v j]
    fin_cases j <;> simp [block, filter2] <;> ring
  refine ⟨?_,?_,?_⟩
  · intro j
    simp only [filter2]
    push_cast
    ring
  · intro j
    rw [lin,filter2]
    push_cast
    ring
  · intro j
    rw [lin,filter2]
    push_cast
    ring

end C19Born.Angles
