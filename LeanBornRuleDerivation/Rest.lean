import LeanBornRuleDerivation.Polarization

/-! The rest preparation and the V3.7 action normalization. -/
noncomputable section
namespace C19Born.Angles
open C19Pauli LeanDirac C19Heisenberg
open Complex (I)


variable (L : ℕ) [NeZero L]

def rest (v : UniformCell2) (k : PeriodicCubicMomentum L) : UniformCell2 :=
  if k = 0 then v else 0

omit [NeZero L] in
theorem rest_live {v : UniformCell2} (hv : v ≠ 0) : ∃ k, rest L v k ≠ 0 :=
  ⟨0, by simpa [rest] using hv⟩

/-- The same scale multiplies all directions and both signs. -/
def scaleSq : ℝ := positiveFrequencyScale chi0 (energy (0 : PeriodicCubicMomentum L)) ^ 2

theorem rest_raw (v : UniformCell2) (u : Direction) (r : ℝ) :
    C19Pauli.raw (rest L v) u r = scaleSq L * uniformCell2Density (filter2 u r v) := by
  unfold C19Pauli.raw
  rw [Finset.sum_eq_single 0]
  · have hz : periodicQuantizedMomentum L 0 = 0 := by
      funext j
      simp [periodicQuantizedMomentum]
    simp [hz, rest, nativeWeight, scaleSq, positivePauliSpatial, uniformCell2Density,
      filter2, block, Fin.sum_univ_succ]
  · intro k _ hk
    simp [rest, hk, nativeWeight, positivePauliSpatial, uniformCell2Density,
      filter2, block, Fin.sum_univ_succ]
  · simp

theorem splits {v : UniformCell2} {a : Direction} (e : Aligned a v) :
    filter2 a 1 v = v ∧ filter2 a (-1) v = 0 := by
  constructor <;> funext j <;> simp [filter2, e j] <;> ring

theorem rest_normalization {v : UniformCell2} (hv : v ≠ 0) {a : Direction}
    (ha : a.dot a = 1) (e : Aligned a v) :
    0 < actionCharge (rest L v) ∧
    actionCharge (rest L v) = scaleSq L * uniformCell2Density v ∧
    reading (rest L v) a = 1/2 := by
  have hp : 0 < actionCharge (rest L v) := by
    rw [action_charge_eq]
    exact charge_pos _ (rest_live L hv)
  have h := exhaust_action _ (rest_live L hv) a ha
  have hzero : uniformCell2Density 0 = 0 := by simp [uniformCell2Density]
  rw [measured_weight, measured_weight, rest_raw, rest_raw, (splits e).1,
    (splits e).2, hzero, mul_zero, add_zero] at h
  refine ⟨hp, h.symm, ?_⟩
  rw [reading, share, share, measured_weight, measured_weight, rest_raw, rest_raw,
    (splits e).1, (splits e).2, hzero, mul_zero, zero_div, h, div_self hp.ne', sub_zero]

/-- Local transverse power, both cubical copies and the action-normalized
four-component packet give identical weights for this rest state. -/
theorem agreement {v : UniformCell2} (hv : v ≠ 0) (u : Direction) (r : ℝ) (b : Bool) :
    let s := share (rest L v) u r
    cornerShare (rest L v) b u r = s ∧
    uniformCell2Density (filter2 u r v) / uniformCell2Density v = s := by
  have H := rest_normalization L hv (axis_unit_of_input hv) (axis_aligned hv)
  have h : scaleSq L ≠ 0 := by
    intro hz
    have hp := H.1
    rw [H.2.1, hz, zero_mul] at hp
    exact lt_irrefl _ hp
  refine ⟨corner_share_eq _ b u r, ?_⟩
  rw [share, measured_weight, rest_raw, H.2.1, mul_div_mul_left _ _ h]

theorem aligned_share {v : UniformCell2} (hv : v ≠ 0) {a : Direction}
    (ha : a.dot a = 1) (e : Aligned a v) (u : Direction) (hu : u.dot u = 1)
    (r : ℝ) (hr : r^2 = 1) :
    share (rest L v) u r = (1 + r * a.dot u)/2 := by
  have sharp := (rest_normalization L hv ha e).2.2
  rw [angular_share _ (rest_live L hv) a ha (by rw [sharp]; norm_num) u hu r hr, sharp]
  ring

end C19Born.Angles
