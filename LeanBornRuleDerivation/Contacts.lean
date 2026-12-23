import LeanBornRuleDerivation.Memory

/-! Exact causal contrasts in one two-layer preparation. -/
noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

namespace Memory

def beam : CubicSite := fun j => if j = 1 then 1 else 0
def mark (p : Field) (t : ℂ) : Field :=
  ⟨fun x j => p.psi x j + if x = beam ∧ j = 0 then t else 0, p.chi⟩

private theorem side (x : CubicSite) : roll (-x) = arm ↔ -x = arm := by
  have twice (y : CubicSite) : roll (roll y) = y := by
    funext j
    by_cases h : j = 0 <;> simp [roll,h]
  have e : roll arm = arm := by decide
  exact ⟨fun h => by simpa only [twice,e] using congrArg roll h, fun h => h ▸ e⟩

private theorem same (a : ℝ) (b z : ℂ) : swap (lab a b z) = lab a b z := by
  have fix (x y : CubicSite) (hy : roll y = y) : roll x = y ↔ x = y := by
    have twice : roll (roll x) = x := by
      funext j
      by_cases h : j = 0 <;> simp [roll,h]
    exact ⟨fun h => by simpa only [twice,hy] using congrArg roll h, fun h => h ▸ hy⟩
  have e : rotate (lab a b z) = lab a b z := by
    unfold rotate
    rw [State.mk.injEq]
    refine ⟨?_,rfl⟩
    funext x j
    have neg : -roll x = roll (-x) := by
      funext k
      by_cases h : k = 0 <;> simp [roll,h]
    simp only [Function.comp_apply, lab, neg, fix x 0 (by decide), fix x arm (by decide), side]
  rw [swap,e,lab_fixed]

private theorem beam_fixed (x : CubicSite) : roll (-x) = beam ↔ x = beam := by
  have e : roll (-beam) = beam := by decide
  have twice : roll (-roll (-x)) = x := by
    funext j
    by_cases h : j = 0 <;> simp [roll,h]
  exact ⟨fun h => by rw [← twice,h,e], fun h => h ▸ e⟩

theorem mark_preserves (p : Field) (t : ℂ) (hp : swap p = p) :
    swap (mark p t) = mark p t := by
  have e : swap (mark p t) = mark (swap p) t := by
    unfold swap mirror rotate
    rw [State.mk.injEq]
    refine ⟨?_,rfl⟩
    funext x j
    fin_cases j <;> simp [flipV, mark, beam_fixed]
  rw [e,hp]

theorem lag (h : ℝ) (p q : Field) (t : ℂ) :
    next h (mark p t) q = mark (next h p q) (-t) := by
  unfold next
  apply State.mk.injEq .. |>.mpr
  refine ⟨?_,rfl⟩
  funext x j
  by_cases he : x = beam ∧ j = 0 <;> simp [mark, advance, he]; ring

theorem off_arm (q : Field) (t : ℂ) : (mark q t).psi arm = q.psi arm := by
  funext j
  simp [mark, show arm ≠ beam by decide]

private theorem edge (q : Field) (t : ℂ) (j : Fin 3) :
    areaLap (mark q t) arm j - areaLap q arm j =
    wedge (q.chi beam) (q.psi beam) j - wedge (q.chi beam) ((mark q t).psi beam) j := by
  have near : ∀ n : C19Neighbor, infiniteGeometry.neighbor arm n = beam ↔ n = 7 := by decide
  unfold areaLap InfiniteDynamics.W lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (7 : C19Neighbor)]
  · dsimp only
    rw [(near 7).mpr rfl, off_arm]
    have hw : c19Weight 7 = 1 := by simp [c19Weight]
    rw [hw, Complex.ofReal_one, one_mul, one_mul]
    simp only [show (mark q t).chi = q.chi from rfl]
    ring
  · intro n _ hn
    have e : (mark q t).psi (infiniteGeometry.neighbor arm n) =
        q.psi (infiniteGeometry.neighbor arm n) := by
      funext k
      simp [mark, near, hn]
    dsimp only
    rw [off_arm, e]
    exact sub_self _
  · simp

theorem edge_response (h : ℝ) (p q : Field) (t : ℂ) (hs : swap q = q) :
    (next h p (mark q t)).psi arm 0 - (next h p q).psi arm 0 =
       (h : ℂ) ^ 2 * (2 / 19 ^ 2) * conj (q.chi arm 2) * q.chi beam 2 * t := by
  have c : q.chi beam 1 = 0 := by
    have e := congrArg (fun s : Field => s.chi beam 1) hs
    change -q.chi (roll (-beam)) 1 = q.chi beam 1 at e
    rw [(beam_fixed beam).mpr rfl] at e
    exact neg_eq_self.mp e
  have a := edge q t 0
  have b := edge q t 1
  simp only [wedge, c, zero_mul, sub_zero] at a b
  have d : areaLap (mark q t) arm 0 = areaLap q arm 0 := by
    apply sub_eq_zero.mp
    rw [a]
    simp [mark]
  have k : areaLap (mark q t) arm 1 = q.chi beam 2 * t + areaLap q arm 1 := by
    apply sub_eq_iff_eq_add.mp
    rw [b]
    simp [mark]
    ring
  simp only [next, advance, gradP, InfiniteDynamics.matterGradient, c3Add,
    c3ScaleReal, off_arm, d, k, adj,
    show (mark q t).chi = q.chi from rfl]
  push_cast
  ring


/-- The live value of χ after the first contact is nonzero on both ends
of the second path for all sufficiently small steps. No small-field limit. -/
theorem live (a d : ℝ) (b c z w : ℂ) (x : CubicSite) :
    ∀ᶠ h : ℝ in nhds 0, (next h (lab a b z) (lab d c w)).chi x 2 ≠ 0 := by
  let k := gradC (lab d c w) x 2
  have hc : ContinuousAt (fun h : ℝ => (2:ℂ)*19 - 19 - (h:ℂ)^2 * k) 0 := by fun_prop
  exact hc.eventually_ne (y := 0) (by norm_num)

/-- Both contrasts in one history. Controls omit just one initial input.
Both responses are nonzero for all sufficiently small positive steps. -/
theorem two_contacts (a d : ℝ) (b c z w t : ℂ) (hw : w ≠ 0) (ht : t ≠ 0)
    {read : Read} (hr : FairLabels read) :
    ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
      let p := lab a b z
      let q := lab d c w
      let f := run h (mark p t) q
      let firstOff := run h (mark p t) (lab d c 0)
      let secondOff := run h p q
      FreelyEvolves h f ∧
      (f 2).psi arm 0 ≠ (firstOff 2).psi arm 0 ∧
      (f 2).psi arm = (secondOff 2).psi arm ∧
      (f 2).chi = (secondOff 2).chi ∧
      (f 3).psi arm 0 ≠ (secondOff 3).psi arm 0 ∧
      (∀ k n, run h (f k) (f (k+1)) n = f (k+n)) ∧
      (∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1)) ∧
      (∀ n, read f n = none) ∧ ∀ side N, counts read f side N = 0 := by
  refine ((live a d b c z w arm).and (live a d b c z w beam)).mono ?_
  intro h hχ hh p q f firstOff secondOff
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  have sp : swap p = p := same a b z
  have sq : swap q = q := same d c w
  have sn : swap (next h p q) = next h p q := by rw [← swap_next, sp, sq]
  have hf : FreelyEvolves h f := free _ _ _
  have h2 : f 2 = mark (next h p q) (-t) := lag _ _ _ _
  refine ⟨hf, ?_, ?_, ?_, ?_, retained_counts hf (mark_preserves p t sp) sq hr⟩
  · apply sub_ne_zero.mp
    have e := response h d c w (mark p t)
    change (next h (mark p t) (lab d c w)).psi arm 0 -
      (next h (mark p t) (lab d c 0)).psi arm 0 ≠ 0
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hw
  · rw [h2, off_arm]
    rfl
  · rw [h2]
    rfl
  · apply sub_ne_zero.mp
    change (next h q (f 2)).psi arm 0 - (next h q (next h p q)).psi arm 0 ≠ 0
    rw [h2, edge_response h q _ _ sn]
    have h₁ : (next h p q).chi arm 2 ≠ 0 := hχ.1
    have h₂ : (next h p q).chi beam 2 ≠ 0 := hχ.2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn)
       (by norm_num)) (by simpa using h₁)) h₂) (neg_ne_zero.mpr ht)

end Memory
end C19Born
