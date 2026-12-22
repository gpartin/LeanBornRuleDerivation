import LeanBornRuleDerivation.Arrival
import LeanBornRuleDerivation.Trials

/-! One history, no intermediate injection of trials or reset of either field. -/
noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

namespace Memory

/-- Half-turn about the detector axis. Composed with the old inversion
it leaves the entire incident plane pointwise fixed. -/
def roll (x : CubicSite) : CubicSite := fun j => if j = 0 then x j else -x j

private def dir (n : C19Neighbor) : C19Neighbor :=
  ![0,1,3,2,5,4,7,6,9,8,11,10,13,12,17,16,15,14] n

theorem roll_sum (f : CubicSite → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun y => f (roll y)) x =
    scalarC19Laplacian infiniteGeometry f (roll x) := by
  have inv : ∀ n, dir (dir n) = n := by decide
  have hw (n : C19Neighbor) : c19Weight (dir n) = c19Weight n := by fin_cases n <;> rfl
  have hc : ∀ (j : Fin 3) (n : C19Neighbor),
      c19Coord j (dir n) = if j = 0 then c19Coord j n else -c19Coord j n := by decide
  have site (n : C19Neighbor) :
      roll (infiniteGeometry.neighbor x n) = infiniteGeometry.neighbor (roll x) (dir n) := by
    funext j
    by_cases e : j = 0 <;> simp [roll, infiniteGeometry, hc, e, add_comm]
  unfold scalarC19Laplacian
  apply Finset.sum_bij (fun n _ => dir n)
  · exact fun _ _ => Finset.mem_univ _
  · intro a _ b _ eq
    simpa only [inv] using congrArg dir eq
  · exact fun n _ => ⟨dir n, Finset.mem_univ _, inv n⟩
  · intro n _
    simp only [hw, site]

def rotate (q : Field) : Field := ⟨q.psi ∘ roll, q.chi ∘ roll⟩
def swap (q : Field) : Field := mirror (rotate q)

theorem swap_next (h : ℝ) (p q : Field) :
    next h (swap p) (swap q) = swap (next h p q) := by
  have ha (x : CubicSite) : areaLap (rotate q) x = areaLap q (roll x) :=
    funext fun j => roll_sum (fun y => wedge (q.chi y) (q.psi y) j) x
  have hc (x : CubicSite) : lap (rotate q).chi x = lap q.chi (roll x) :=
    funext fun j => roll_sum (fun y => q.chi y j) x
  unfold swap
  rw [mirror_next]
  refine congrArg mirror ?_
  simp only [next, gradP, gradC, ha, hc]
  rfl

theorem persistent {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f)
    (hp : swap (f 0) = f 0) (hq : swap (f 1) = f 1) : ∀ n, swap (f n) = f n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hp
  | one => exact hq
  | more n i j =>
    have e := unique_step (hf n) (next_step h (f n) (f (n+1)))
    rw [e, ← swap_next, i, j]

theorem tied {q : Field} (he : swap q = q) :
    strength q arm 1 = strength q (-arm) (-1) := by
  have e := exchange (rotate q) arm 1
  change strength (swap q) arm 1 = _ at e
  rw [he] at e
  have hr : roll (-arm) = -arm := by decide
  simpa only [strength, rotate, Function.comp_apply, hr] using e

/-- Every sample includes the stored previous layer, even at an arbitrary
observation time. No rule has to use instantaneous intensity. -/
theorem retained {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f) (k n : ℕ) :
    run h (f k) (f (k+1)) n = f (k+n) := by
  have hs : FreelyEvolves h (fun i => f (k+i)) :=
    fun i => by simpa only [← Nat.add_assoc] using hf (k+i)
  exact (congrFun (unique_run hs) n).symm

abbrev Read := (ℕ → Field) → ℕ → Option Bool

/-- Label consistency only. The two labels reverse when the whole lab
exchanges arms. A missing exclusive outcome remains missing. -/
def FairLabels (read : Read) :=
  ∀ f n, read (fun j => swap (f j)) n = (read f n).map Bool.not

theorem silent {f : ℕ → Field} (he : ∀ n, swap (f n) = f n)
    {read : Read} (hr : FairLabels read) (n : ℕ) : read f n = none := by
  have e := hr f n
  rw [show (fun j => swap (f j)) = f from funext he] at e
  cases h : read f n with
  | none => rfl
  | some b => rw [h] at e; cases b <;> contradiction

def counts (read : Read) (f : ℕ → Field) (b : Bool) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => read f n = some b).card

theorem retained_counts {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f)
    (hp : swap (f 0) = f 0) (hq : swap (f 1) = f 1)
    {read : Read} (hr : FairLabels read) :
    (∀ k n, run h (f k) (f (k+1)) n = f (k+n)) ∧
    (∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1)) ∧
    (∀ n, read f n = none) ∧ ∀ b N, counts read f b N = 0 := by
  have hs := persistent hf hp hq
  have he := silent hs hr
  refine ⟨retained hf, fun n => tied (hs n), he, ?_⟩
  intro b N
  simp [counts, he]

end Memory
end C19Born
