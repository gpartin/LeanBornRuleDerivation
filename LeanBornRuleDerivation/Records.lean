import LeanBornRuleDerivation.Contacts

/-! An exact test of the role of both layers in any arm preference. -/
noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

namespace Memory

theorem backwards (h : ℝ) (p q : Field) : next h (next h p q) q = p := by
  have e (u v g : C3) : advance h (advance h u v g) v g = u := by
    funext j
    unfold advance
    ring
  simp only [next, e]

/-- Neither an exactly exchange-asymmetric pair nor a symmetric pair
can turn into the other at any finite time in a closed apparatus. -/
theorem symmetry_iff {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f) (k : ℕ) :
    (swap (f k) = f k ∧ swap (f (k+1)) = f (k+1)) ↔
    (swap (f 0) = f 0 ∧ swap (f 1) = f 1) := by
  refine ⟨?_, fun e => ⟨persistent hf e.1 e.2 k, persistent hf e.1 e.2 (k+1)⟩⟩
  induction k with
  | zero => exact id
  | succ k ih =>
    rintro ⟨e₁,e₂⟩
    apply ih
    refine ⟨?_,e₁⟩
    have e : next h (f (k+2)) (f (k+1)) = f k := by
      rw [unique_step (hf k) (next_step h _ _), backwards]
    rw [← e, ← swap_next, e₁, e₂]

/-- A diagnostic of all strict wins, with ties left unresolved. -/
def stronger (sample : ℕ → ℕ) : Read := fun f n =>
  let l := strength (f (sample n)) arm 1
  let r := strength (f (sample n)) (-arm) (-1)
  if l > r then some true else if r > l then some false else none

theorem stronger_labels (sample : ℕ → ℕ) : FairLabels (stronger sample) := by
  intro f n
  have e (q : Field) (x : CubicSite) (r : ℝ) (hx : roll (-x) = -x) :
      strength (swap q) x r = strength q (-x) (-r) := by
    rw [swap,exchange]
    simp only [strength,rotate,Function.comp_apply,hx]
  unfold stronger
  simp only [e _ arm 1 (by decide), e _ (-arm) (-1) (by decide), neg_neg]
  split_ifs <;> first | rfl | linarith

theorem diagnostic {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f)
    (k : ℕ) (h₁ : swap (f k) = f k) (h₂ : swap (f (k+1)) = f (k+1))
    (sample : ℕ → ℕ) (N : ℕ) :
    counts (stronger sample) f true N = 0 ∧ counts (stronger sample) f false N = 0 := by
  obtain ⟨hp,hq⟩ := (symmetry_iff hf k).mp ⟨h₁,h₂⟩
  have c := (retained_counts hf hp hq (stronger_labels sample)).2.2.2
  exact ⟨c true N, c false N⟩

open Filter

/-- Equal central weights and two distinguishable arrivals coexist with
zero strict wins at every sampling schedule in this symmetric preparation. -/
theorem equal_weights_no_wins (a d : ℝ) (b c z w t : ℂ) (hw : w ≠ 0) (ht : t ≠ 0)
    (sample : ℕ → ℕ) :
    ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
      let p := lab a b z
      let q := lab d c w
      let f := run h (mark p t) q
      FreelyEvolves h f ∧
      (∀ r : ℝ, r ^ 2 = 1 → strength (f 1) 0 r = Complex.normSq w / 2) ∧
      0 < Complex.normSq w / 2 ∧
      (f 2).psi arm 0 ≠ (run h (mark p t) (lab d c 0) 2).psi arm 0 ∧
      (f 3).psi arm 0 ≠ (run h p q 3).psi arm 0 ∧
      (∀ n, stronger sample f n = none) ∧
      ∀ side N, counts (stronger sample) f side N = 0 := by
  refine (two_contacts a d b c z w t hw ht (stronger_labels sample)).mono ?_
  intro h rule hh p q f
  obtain ⟨hf, first, _, _, second, _, _, silentAt, zero⟩ := rule hh
  exact ⟨hf, central_halves d c w, half_pos (Complex.normSq_pos.mpr hw), first, second,
    silentAt, zero⟩

end Memory
end C19Born
