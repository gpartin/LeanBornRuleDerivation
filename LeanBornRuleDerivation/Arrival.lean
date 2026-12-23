import LeanBornRuleDerivation.Apparatus

/-! Compare changing only the central signal on the current layer. -/
noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate


private theorem near_origin : ∀ n : C19Neighbor,
    infiniteGeometry.neighbor arm n = 0 ↔ n = 1 := by decide

private theorem field_off (a : ℝ) (b z : ℂ) (x : CubicSite) (hx : x ≠ 0) :
    (lab a b z).psi x = (lab a b 0).psi x := by
  funext j
  simp [lab, hx]

private theorem lap_delta (a : ℝ) (b z : ℂ) :
    areaLap (lab a b z) arm 1 - areaLap (lab a b 0) arm 1 = 38 * z := by
  unfold areaLap InfiniteDynamics.W lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (1 : C19Neighbor)]
  · dsimp only
    rw [(near_origin 1).mpr rfl, field_off a b z arm arm_ne]
    norm_num [wedge, lab, C19Pauli.Receiver.axial, c19Weight,
      arm_ne, Ne.symm arm_ne]
    ring
  · intro n _ hn
    dsimp only
    rw [field_off a b z arm arm_ne, field_off a b z _ (mt (near_origin n).mp hn)]
    exact sub_self _
  · simp

theorem response (h a : ℝ) (b z : ℂ) (p : Field) :
    (next h p (lab a b z)).psi arm 0 - (next h p (lab a b 0)).psi arm 0 =
      4 * (h : ℂ) ^ 2 * z := by
  have e := lap_delta a b z
  have hk : (lab a b z).chi arm = C19Pauli.Receiver.axial := rfl
  have hk' : (lab a b 0).chi arm = C19Pauli.Receiver.axial := rfl
  simp only [next, advance, gradP, InfiniteDynamics.matterGradient, c3Add,
    c3ScaleReal, field_off a b z arm arm_ne,
    hk, hk', adj]
  rw [sub_eq_iff_eq_add.mp e]
  norm_num [C19Pauli.Receiver.axial, map_ofNat]
  ring

/-- The signal reaches both opposed references with the same nonzero
change, including with independent initial phases on the two layers. -/
theorem active_pair (h a d : ℝ) (b c z w : ℂ) (hh : h ≠ 0) (hw : w ≠ 0) :
    let f := run h (lab a b z) (lab d c w)
    let g := run h (lab a b z) (lab d c 0)
    let change := fun x => (f 2).psi x 0 - (g 2).psi x 0
    change arm ≠ 0 ∧ change (-arm) = change arm ∧
      ∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1) := by
  intro f g change
  have hf := all_times h a d b c z w
  have hg := all_times h a d b c z 0
  have same (q : Field) (he : mirror q = q) : q.psi (-arm) 0 = q.psi arm 0 :=
    congrArg (fun r : Field => r.psi arm 0) he
  refine ⟨?_, ?_, fun n => (hf.2 n).2.1⟩
  · have ec : change arm = 4*(h:ℂ)^2*w := by
      simp only [change, f, g, InfiniteDynamics.run, InfiniteDynamics.evolve, response]
    rw [ec]
    have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hw
  · unfold change
    rw [same (f 2) (hf.2 2).1, same (g 2) (hg.2 2).1]

end C19Born
