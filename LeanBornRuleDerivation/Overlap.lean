import LeanBornRuleDerivation.Unique
import LeanBornRuleDerivation.Arms

/-! Reconstruct two spin fractions without calling the spin filter in the meter. -/
noncomputable section
namespace C19Born.Optics
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open C19Pauli C19Born.Angles
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate
open Complex (I)

/-- Complex overlap of the two transverse amplitudes. -/
def overlap (s v : UniformCell2) := conj (s 0) * v 0 + conj (s 1) * v 1

theorem overlap_angle {s v : UniformCell2} (hs : s ≠ 0) (hv : v ≠ 0) :
    Complex.normSq (overlap s v) / (uniformCell2Density s * uniformCell2Density v) =
      (1 + (axis v).dot (axis s)) / 2 := by
  have a := (size_pos hs).ne'
  have b := (size_pos hv).ne'
  unfold Direction.dot axis
  field_simp
  simp [uniformCell2Density, Fin.sum_univ_two, overlap, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem in_phase (r w : UniformCell2) :
    (uniformCell2Density w + uniformCell2Density r -
      uniformCell2Density (fun j => w j - r j)) / 2 = (overlap r w).re := by
  simp [uniformCell2Density, Fin.sum_univ_two, overlap, Complex.normSq_apply, Complex.mul_re]
  ring

private theorem shifted (r w : UniformCell2) :
    (overlap (quarter r) w).re = (overlap r w).im := by
  simp [quarter, overlap, Complex.mul_re, Complex.mul_im]
  ring

private theorem normalized {k : ℝ} (hk : k ≠ 0) (s v : UniformCell2) :
    let w := fun j => (k : ℂ) * v j
    Complex.normSq (overlap s w) / (uniformCell2Density s * uniformCell2Density w) =
      Complex.normSq (overlap s v) / (uniformCell2Density s * uniformCell2Density v) := by
  intro w
  have he : overlap s w = k * overlap s v := by unfold overlap w; ring
  have hw : uniformCell2Density w = k ^ 2 * uniformCell2Density v := scaled_two_density k v
  rw [he, hw, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [show uniformCell2Density s * (k ^ 2 * uniformCell2Density v) =
    (k * k) * (uniformCell2Density s * uniformCell2Density v) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero hk hk)

theorem meter_angle {h : ℝ} (hh : 0 < h) (p : Field) {v s : UniformCell2}
    (hv : v ≠ 0) (hs : s ≠ 0) {n m : C19Neighbor} (hn : n.val < 6) (hm : m.val < 6)
    (en : Receiver.transverse (p.psi (tip n)) = s)
    (em : Receiver.transverse (p.psi (tip m)) = quarter s)
    (eb : Receiver.transverse (p.psi (tip 4)) = 0) :
    meter p (run h p (pulse v) 2) n m = (1 + (axis v).dot (axis s)) / 2 := by
  let f := run h p (pulse v) 2
  let w : UniformCell2 := fun j => ((4 * h ^ 2 : ℝ) : ℂ) * v j
  have blank : power f 4 = uniformCell2Density w := by
    unfold power f
    rw [response h p v 4 (by decide), eb]
    simp [w]
  have diff (i : C19Neighbor) (hi : i.val < 6) :
      signal p f i = (overlap (Receiver.transverse (p.psi (tip i))) w).re := by
    rw [signal, blank]
    unfold power f
    rw [response h p v i hi]
    exact in_phase _ _
  change meter p f n m = _
  rw [meter, diff n hn, diff m hm, blank, power, en, em, shifted]
  rw [← overlap_angle hs hv, ← normalized (k := 4 * h ^ 2) (by positivity) s v]
  simp only [Complex.normSq_apply, pow_two, w]

end C19Born.Optics
