import LeanBornRuleDerivation.Live

/-! A single free history with four phase references and one blank face. -/
noncomputable section
namespace C19Born.Optics
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open C19Pauli C19Born.Angles
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate
open Complex (I)

/-- Site on the specified C19 bond from the origin. -/
def tip (n : C19Neighbor) : CubicSite := fun j => c19Coord j n

/-- Reference orientation shifted by a quarter of a turn. -/
def quarter (v : UniformCell2) : UniformCell2 := fun j => I * v j

/-- Prepare references before the signal. The fifth face is blank. -/
def refs (s t : UniformCell2) : Field :=
  ⟨fun x => if x = tip 0 then Action.lift2 s else
    if x = tip 1 then Action.lift2 (quarter s) else
    if x = tip 2 then Action.lift2 t else
    if x = tip 3 then Action.lift2 (quarter t) else 0, fun _ => Receiver.axial⟩

/-- Second layer of the Cauchy data. -/
def pulse (v : UniformCell2) : Field :=
  ⟨fun x => if x = 0 then Action.lift2 v else 0, fun _ => Receiver.axial⟩

private theorem near : ∀ n : C19Neighbor, n.val < 6 →
    ∀ k : C19Neighbor, infiniteGeometry.neighbor (tip n) k = 0 ↔ k = c19Reverse n := by
  intro n
  fin_cases n <;> decide

private theorem faces : ∀ n : C19Neighbor, n.val < 6 →
    tip n ≠ 0 ∧ (c19Reverse n).val < 6 := by decide

private theorem lap_face (v : UniformCell2) (n : C19Neighbor) (hn : n.val < 6) (j : Fin 3) :
    areaLap (pulse v) (tip n) j = -2 * wedge Receiver.axial (Action.lift2 v) j := by
  have he := faces n hn
  unfold areaLap InfiniteDynamics.W lap scalarC19Laplacian
  rw [Finset.sum_eq_single (c19Reverse n)]
  · dsimp only
    rw [(near n hn _).mpr rfl]
    fin_cases j <;> norm_num [pulse, he.1, c19Weight, he.2, wedge] <;> ring
  · intro k _ hk
    simp [pulse, he.1, mt (near n hn k).mp hk]
  · simp

theorem response (h : ℝ) (p : Field) (v : UniformCell2) (n : C19Neighbor) (hn : n.val < 6) :
    Receiver.transverse ((run h p (pulse v) 2).psi (tip n)) =
      fun j => ((4 * h ^ 2 : ℝ) : ℂ) * v j - Receiver.transverse (p.psi (tip n)) j := by
  funext j
  change Receiver.transverse ((next h p (pulse v)).psi (tip n)) j = _
  have he := (faces n hn).1
  fin_cases j <;>
    simp only [Receiver.transverse, next, advance, gradP,
      c3Add, c3ScaleReal, adj,
      lap_face v n hn] <;>
    norm_num [pulse, he, Receiver.axial, wedge, Action.lift2, map_ofNat] <;> ring

/-- Only transverse intensities are read. -/
def power (p : Field) (n : C19Neighbor) := uniformCell2Density (Receiver.transverse (p.psi (tip n)))

/-- Recover the in-phase or quadrature interference term. -/
def signal (p f : Field) (n : C19Neighbor) := (power f 4 + power p n - power f n)/2

/-- Normalize by the recorded reference and blank intensities. -/
def meter (p f : Field) (n m : C19Neighbor) :=
  (signal p f n ^ 2 + signal p f m ^ 2) / (power p n * power f 4)

theorem readings (s t : UniformCell2) :
    let r := fun n => Receiver.transverse ((refs s t).psi (tip n))
    r 0 = s ∧ r 1 = quarter s ∧ r 2 = t ∧ r 3 = quarter t ∧ r 4 = 0 := by
  intro r
  refine ⟨?_,?_,?_,?_,?_⟩ <;> funext j <;> fin_cases j <;>
    norm_num [r, refs, Receiver.transverse, Action.lift2, show tip 1 ≠ tip 0 by decide,
      show tip 2 ≠ tip 0 by decide, show tip 2 ≠ tip 1 by decide,
      show tip 3 ≠ tip 0 by decide, show tip 3 ≠ tip 1 by decide, show tip 3 ≠ tip 2 by decide,
      show tip 4 ≠ tip 0 by decide, show tip 4 ≠ tip 1 by decide, show tip 4 ≠ tip 2 by decide,
      show tip 4 ≠ tip 3 by decide]

end C19Born.Optics
