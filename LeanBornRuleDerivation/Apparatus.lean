import LeanBornRuleDerivation.Mirror

/-! A single joint preparation and two spin-sensitive, exchanged arms. -/
noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

open C19Pauli
open LeanDirac (UniformCell2 uniformCell2Density)

def arm : CubicSite := fun j => if j = 0 then 1 else 0

theorem arm_ne : arm ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [arm] at this

theorem distinct : arm ≠ -arm := by
  intro h
  have := congrFun h 0
  norm_num [arm] at this

/-- Common longitudinal matter b, a central signal z, and two real references
with amplitude a. They coexist in a single state. Only initial data are set. -/
def lab (a : ℝ) (b z : ℂ) : Field where
  psi x j :=
    if j = 0 then (if x = 0 then z else 0) +
      (if x = arm then (a:ℂ) else 0) + (if -x = arm then (a:ℂ) else 0)
    else if j = 1 then
      (if x = arm then (a:ℂ) else 0) - (if -x = arm then (a:ℂ) else 0)
    else b
  chi _ := Receiver.axial

theorem occupied (a : ℝ) (b z : ℂ) (hb : b ≠ 0) (x : CubicSite) :
    (lab a b z).psi x ≠ 0 := fun h => hb (congrFun h 2)

theorem lab_fixed (a : ℝ) (b z : ℂ) : mirror (lab a b z) = lab a b z := by
  unfold mirror lab
  rw [State.mk.injEq]
  constructor
  · funext x j
    fin_cases j <;> simp [flipV]
    ring
  · funext x j
    fin_cases j <;> simp [flipV, Receiver.axial]

theorem source (a : ℝ) (b z : ℂ) :
    Receiver.transverse ((lab a b z).psi 0) = fun j => z * C19Pauli.basis 0 j := by
  funext j
  fin_cases j <;> simp [Receiver.transverse, lab, Ne.symm arm_ne, C19Pauli.basis]

theorem preparations (a : ℝ) (b z : ℂ) (r : ℝ) (hr : r^2 = 1) :
    let x := if r = 1 then arm else -arm
    let v := Receiver.transverse ((lab a b z).psi x)
    v = Contact.reference 1 r a ∧ block (axisDir 2) v = fun j => (r:ℂ)/2 * v j := by
  intro x v
  have e : v = Contact.reference 1 r a := by
    rcases sq_eq_one_iff.mp hr with e|e <;> subst r <;> funext j <;> fin_cases j <;>
      norm_num [v, x, Receiver.transverse, lab, arm_ne, distinct, Ne.symm distinct,
        Contact.reference]
  exact ⟨e, by rw [e]; exact Contact.reference_spin 1 r a hr⟩

/-- Squared transverse projections at an individual material site. -/
def strength (q : Field) (x : CubicSite) (r : ℝ) :=
  uniformCell2Density (filter2 (axisDir 2) r (Receiver.transverse (q.psi x)))

theorem exchange (q : Field) (x : CubicSite) (r : ℝ) :
    strength (mirror q) x r = strength q (-x) (-r) := by
  have e : filter2 (axisDir 2) r (Receiver.transverse ((mirror q).psi x)) =
      fun j => if j = 1 then
        -(filter2 (axisDir 2) (-r) (Receiver.transverse (q.psi (-x))) j)
      else filter2 (axisDir 2) (-r) (Receiver.transverse (q.psi (-x))) j := by
    funext j
    fin_cases j <;> simp [mirror, flipV, filter2, axisDir, block, Receiver.transverse] <;> ring
  unfold strength
  rw [e]
  simp [uniformCell2Density, Fin.sum_univ_succ]

theorem central_halves (a : ℝ) (b z : ℂ) (r : ℝ) (hr : r^2 = 1) :
    strength (lab a b z) 0 r = Complex.normSq z / 2 := by
  rw [strength, source]
  exact Receiver.side_power 0 z r hr

/-- The field and both arm intensities come from one free solution. -/
theorem all_times (h a d : ℝ) (b c z w : ℂ) :
    let f := run h (lab a b z) (lab d c w)
    FreelyEvolves h f ∧ ∀ n, mirror (f n) = f n ∧
      strength (f n) arm 1 = strength (f n) (-arm) (-1) ∧
      density ((f n).psi arm) = density ((f n).psi (-arm)) ∧
      density ((f n).chi arm) = density ((f n).chi (-arm)) := by
  intro f
  have hf : FreelyEvolves h f := free _ _ _
  refine ⟨hf, fun n => ?_⟩
  have e := no_breaking hf (by simp only [f, InfiniteDynamics.run, InfiniteDynamics.evolve, lab_fixed]) (by simp only [f, InfiniteDynamics.run, InfiniteDynamics.evolve, lab_fixed]) n
  have t := exchange (f n) arm 1
  rw [e] at t
  have p := congrArg (fun q : Field => density (q.psi arm)) e
  have k := congrArg (fun q : Field => density (q.chi arm)) e
  exact ⟨e, t, by simpa only [mirror, density_flip] using p.symm,
    by simpa only [mirror, density_flip] using k.symm⟩

/-- A record function may inspect the entire history. An exchange-respecting
binary label cannot even be defined on this history without a tie. -/
theorem no_exclusive_record {f : ℕ → Field} (he : ∀ n, mirror (f n) = f n)
    (record : (ℕ → Field) → Bool) :
    record (fun n => mirror (f n)) ≠ !(record f) := by
  rw [show (fun n => mirror (f n)) = f from funext he]
  cases record f <;> decide

end C19Born
