import LeanBornRuleDerivation.Evolution
import LeanPauliDerivation

/-! Exchange of two material arms on the unbounded C19 lattice. -/
noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate


def flipV (v : C3) : C3 := fun j => if j = 1 then -v j else v j
def flipW (v : C3) : C3 := fun j => if j = 1 then v j else -v j

def mirror (q : Field) : Field :=
  ⟨fun x => flipV (q.psi (-x)), fun x => flipV (q.chi (-x))⟩

theorem twice (q : Field) : mirror (mirror q) = q := by
  have e (v : C3) : flipV (flipV v) = v := by
    funext j
    by_cases h : j = 1 <;> simp [flipV, h]
  simp [mirror, e]

theorem density_flip (v : C3) : density (flipV v) = density v := by
  simp [density, flipV, Fin.sum_univ_succ]

theorem wedge_flip (u v : C3) : wedge (flipV u) (flipV v) = flipW (wedge u v) := by
  funext j
  fin_cases j <;> simp [wedge, flipV, flipW] <;> ring

theorem adj_flip (c w : C3) : adj (flipV c) (flipW w) = flipV (adj c w) := by
  funext j
  fin_cases j <;> simp [adj, flipV, flipW]
  ring

theorem reverse_sum (f : CubicSite → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun y => f (-y)) x =
    scalarC19Laplacian infiniteGeometry f (-x) := by
  have inv (n : C19Neighbor) : c19Reverse (c19Reverse n) = n := by fin_cases n <;> rfl
  have hw (n : C19Neighbor) : c19Weight (c19Reverse n) = c19Weight n := by fin_cases n <;> rfl
  have site (n : C19Neighbor) :
      -(infiniteGeometry.neighbor x n) = infiniteGeometry.neighbor (-x) (c19Reverse n) := by
    funext j
    simp [infiniteGeometry, c19_reverse_coord, neg_add_rev, add_comm]
  unfold scalarC19Laplacian
  apply Finset.sum_bij (fun n _ => c19Reverse n)
  · exact fun _ _ => Finset.mem_univ _
  · intro a _ b _ eq
    simpa only [inv] using congrArg c19Reverse eq
  · exact fun n _ => ⟨c19Reverse n, Finset.mem_univ _, inv n⟩
  · intro n _
    simp only [hw, site]

theorem neg_sum (f : CubicSite → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun y => -f y) x =
    -scalarC19Laplacian infiniteGeometry f x := by
  unfold scalarC19Laplacian
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  ring

theorem mirror_area (q : Field) (x : CubicSite) :
    areaLap (mirror q) x = flipW (areaLap q (-x)) := by
  funext j
  by_cases e : j = 1 <;>
    simp only [areaLap, lap, mirror, wedge_flip, flipW, e, ite_true, ite_false,
      neg_sum]
  · exact reverse_sum (fun y => wedge (q.chi y) (q.psi y) 1) x
  · exact congrArg Neg.neg (reverse_sum (fun y => wedge (q.chi y) (q.psi y) j) x)

theorem mirror_spring (q : Field) (x : CubicSite) :
    lap (mirror q).chi x = flipV (lap q.chi (-x)) := by
  funext j
  by_cases e : j = 1 <;>
    simp only [lap, mirror, flipV, e, ite_true, ite_false, neg_sum]
  · exact congrArg Neg.neg (reverse_sum (fun y => q.chi y 1) x)
  · exact reverse_sum (fun y => q.chi y j) x

private theorem addV (u v : C3) :
    c3Add (flipV u) (flipV v) = flipV (c3Add u v) := by
  funext j
  by_cases e : j = 1 <;> simp [c3Add, flipV, e, add_comm]

private theorem scaleV (a : ℝ) (u : C3) :
    c3ScaleReal a (flipV u) = flipV (c3ScaleReal a u) := by
  funext j
  by_cases e : j = 1 <;> simp [c3ScaleReal, flipV, e]

theorem mirror_gradP (q : Field) (x : CubicSite) :
    gradP (mirror q) x = flipV (gradP q (-x)) := by
  unfold gradP
  rw [mirror_area]
  simp only [mirror, density_flip, adj_flip, scaleV, addV]

theorem mirror_gradC (q : Field) (x : CubicSite) :
    gradC (mirror q) x = flipV (gradC q (-x)) := by
  unfold gradC
  rw [mirror_area, mirror_spring]
  simp only [mirror, density_flip, adj_flip, scaleV, addV]

theorem mirror_next (h : ℝ) (p q : Field) :
    next h (mirror p) (mirror q) = mirror (next h p q) := by
  have e (u v w : C3) : advance h (flipV u) (flipV v) (flipV w) =
      flipV (advance h u v w) := by
    funext j
    by_cases hj : j = 1 <;> simp [advance, flipV, hj]
    ring
  unfold next
  simp only [mirror_gradP, mirror_gradC]
  simp only [mirror, e]

theorem mirror_run (h : ℝ) (p q : Field) (n : ℕ) :
    run h (mirror p) (mirror q) n = mirror (run h p q n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [run]
  | one => simp only [run]
  | more n i j => rw [run, i, j, mirror_next, ← run.eq_3]

/-- Two symmetric starting layers suffice, regardless of how long the
apparatus is allowed to evolve or the strength of the feedback. -/
theorem no_breaking {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f)
    (hp : mirror (f 0) = f 0) (hq : mirror (f 1) = f 1) (n : ℕ) :
    mirror (f n) = f n := by
  have eq : f n = run h (f 0) (f 1) n := congrFun (unique_run hf) n
  rw [eq, ← mirror_run, hp, hq]

end C19Born
