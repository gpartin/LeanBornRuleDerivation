import LeanBornRuleDerivation.Angles

/-! Evaluate the unmodified V3.7 action on the input and each linear
component separately. No squared projection occurs in the definition. -/
noncomputable section
namespace C19Born.Angles
open C19Pauli LeanDirac C19Heisenberg
open Complex (I)


variable (L : ℕ) [NeZero L]

def componentCharge (v : UniformCell2) (u : Direction) (r : ℝ) : ℝ :=
  actionCharge (rest L (filter2 u r v))

theorem charge_at_rest (v : UniformCell2) :
    actionCharge (rest L v) =
      energy (0 : PeriodicCubicMomentum L) * uniformCell2Density v := by
  rw [action_charge_eq, charge, periodic_positive_native_packet_charge, Finset.sum_eq_single 0]
  · simp [rest]
  · intro k _ hk
    simp [rest, hk, uniformCell2Density]
  · simp

theorem component_ratio {v : UniformCell2} (hv : v ≠ 0) (u : Direction) (r : ℝ) :
    componentCharge L v u r / actionCharge (rest L v) = share (rest L v) u r := by
  have hp : 0 < energy (0 : PeriodicCubicMomentum L) := shell_pos _
  rw [componentCharge, charge_at_rest, charge_at_rest, mul_div_mul_left _ _ hp.ne']
  exact (agreement L hv u r false).2

/-- No angular hypothesis on v or u beyond a nonzero input and unit analyzer.
The common factor is the charge of the actual input, even at the poles. -/
theorem weights_from_action (v : UniformCell2) (hv : v ≠ 0) (u : Direction) (hu : u.dot u = 1) :
    let θ := angle (axis v) u
    let Q := actionCharge (rest L v)
    let plus := componentCharge L v u 1
    let minus := componentCharge L v u (-1)
    0 < Q ∧ plus + minus = Q ∧
    plus / Q = Real.cos (θ/2)^2 ∧ minus / Q = Real.sin (θ/2)^2 ∧
    ∀ b : Bool, cornerShare (rest L v) b u 1 = plus / Q ∧
                cornerShare (rest L v) b u (-1) = minus / Q := by
  intro θ Q plus minus
  have hp : 0 < Q := (rest_normalization L hv (axis_unit_of_input hv) (axis_aligned hv)).1
  have ep : plus / Q = share (rest L v) u 1 := component_ratio L hv u 1
  have em : minus / Q = share (rest L v) u (-1) := component_ratio L hv u (-1)
  have e := half_angle L v hv u hu
  have a : plus / Q = Real.cos (θ/2)^2 := ep.trans e.1
  have b : minus / Q = Real.sin (θ/2)^2 := em.trans e.2
  refine ⟨hp, ?_, a, b, ?_⟩
  · have total : (plus + minus)/Q = 1 := by
      rw [add_div, a, b, add_comm]
      exact Real.sin_sq_add_cos_sq _
    exact (div_eq_one_iff_eq hp.ne').mp total
  · intro c
    rw [corner_share_eq, corner_share_eq, ep, em]
    exact ⟨rfl, rfl⟩

end C19Born.Angles
