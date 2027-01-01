import LeanBornRuleDerivation.Bridge
import LeanBornRuleDerivation.ActionWeights
import LeanBornRuleDerivation.Contacts
import LeanBornRuleDerivation.Records
import LeanBornRuleDerivation.PhyslibComparison
import LeanBornRuleDerivation.TauCetiComparison
import LeanBornRuleDerivation.MathlibProjectionComparison

noncomputable section
namespace C19Born
open LeanEinstein.Stage1

/-- A nonzero transverse signal reaches two distinct arms in one free
experiment. No deterministic binary record can exchange its labels on
exchanging the arms of this experiment. -/
theorem joint_detector (h a d : ℝ) (b c z w : ℂ) (hh : h ≠ 0) (hw : w ≠ 0) :
    let f := run h (lab a b z) (lab d c w)
    let g := run h (lab a b z) (lab d c 0)
    let change := fun x => (f 2).psi x 0 - (g 2).psi x 0
    FreelyEvolves h f ∧ arm ≠ -arm ∧
    (∀ r : ℝ, r^2 = 1 → strength (f 1) 0 r = Complex.normSq w / 2) ∧
    change arm ≠ 0 ∧ change (-arm) = change arm ∧
    (∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1)) ∧
    ∀ record : (ℕ → Field) → Bool, record (fun n => mirror (f n)) ≠ !(record f) := by
  intro f g change
  obtain ⟨hs, ht⟩ := all_times h a d b c z w
  obtain ⟨hne, he, hp⟩ := active_pair h a d b c z w hh hw
  exact ⟨hs, distinct, central_halves d c w, hne, he, hp,
    no_exclusive_record (f := f) (fun n => (ht n).1)⟩

end C19Born
