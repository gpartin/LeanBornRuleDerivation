import LeanBornRuleDerivation.Rest
import LeanBornRuleDerivation.Apparatus

/-! Relative angle laws for readout powers, without a sampling postulate. -/
noncomputable section
namespace C19Born.Angles
open C19Pauli LeanDirac C19Heisenberg
open Complex (I)


def angle (a u : Direction) : ℝ := Real.arccos (a.dot u)

theorem angle_cos {a u : Direction} (ha : a.dot a = 1) (hu : u.dot u = 1) :
    Real.cos (angle a u) = a.dot u := by
  unfold angle
  apply Real.cos_arccos <;> unfold Direction.dot at *
  · nlinarith [sq_nonneg (a.x+u.x), sq_nonneg (a.y+u.y), sq_nonneg (a.z+u.z)]
  · nlinarith [sq_nonneg (a.x-u.x), sq_nonneg (a.y-u.y), sq_nonneg (a.z-u.z)]

variable (L : ℕ) [NeZero L]

/-- Start with the two amplitudes alone. There is no sharp-reading hypothesis. -/
theorem half_angle (v : UniformCell2) (hv : v ≠ 0) (u : Direction) (hu : u.dot u = 1) :
    let θ := angle (axis v) u
    share (rest L v) u 1 = Real.cos (θ/2)^2 ∧
    share (rest L v) u (-1) = Real.sin (θ/2)^2 := by
  intro θ
  have ha := axis_unit_of_input hv
  have hc : (axis v).dot u = 2 * Real.cos (θ/2)^2 - 1 := by
    rw [← Real.cos_two_mul, show 2 * (θ/2) = θ by ring]
    exact (angle_cos ha hu).symm
  have w := aligned_share L hv ha (axis_aligned hv) u hu
  rw [w 1 (by norm_num), w (-1) (by norm_num), hc]
  constructor <;> linarith [Real.sin_sq_add_cos_sq (θ/2)]

/-- For every preparation axis one nonzero field works simultaneously for
every analyzer, phase choice, corner copy and output sign. -/
theorem all_axes (a : Direction) (ha : a.dot a = 1) :
    ∃ v : UniformCell2, v ≠ 0 ∧ Aligned a v ∧
      0 < actionCharge (rest L v) ∧
      ∀ (u : Direction), u.dot u = 1 → ∀ (r : ℝ), r^2 = 1 →
      ∀ (b : Bool) (z : PeriodicCubicMomentum L → ℂ), (∀ k, Complex.normSq (z k) = 1) →
        let s := share (rest L v) u r
        cornerShare (rephase (rest L v) z) b u r = s ∧
        uniformCell2Density (filter2 u r v) / uniformCell2Density v = s ∧
        s = (1 + r * a.dot u)/2 := by
  obtain ⟨v,hv,e⟩ := realize a ha
  refine ⟨v,hv,e,(rest_normalization L hv ha e).1, ?_⟩
  intro u hu r hr b z hz s
  refine ⟨?_, (agreement L hv u r b).2, aligned_share L hv ha e u hu r hr⟩
  rw [corner_share_eq, share_rephase _ _ hz]

/-- The original input is basis 0, aligned with negative cubical X. -/
def analyzer (θ φ : ℝ) : Direction :=
  ⟨-Real.cos θ, Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ⟩

theorem analyzer_unit (θ φ : ℝ) : (analyzer θ φ).dot (analyzer θ φ) = 1 := by
  simp only [analyzer, Direction.dot]
  linear_combination Real.sin_sq_add_cos_sq θ + Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ

theorem original (b : Bool) (θ φ : ℝ) (r : ℝ) (hr : r^2 = 1) :
    cornerShare (prepared L 0) b (analyzer θ φ) r = (1 + r * Real.cos θ)/2 := by
  let a : Direction := ⟨-1,0,0⟩
  have hv : C19Pauli.basis 0 ≠ 0 := by
    intro e
    simpa [C19Pauli.basis] using congrFun e 0
  have he : Aligned a (C19Pauli.basis 0) := by
    intro j
    fin_cases j <;> norm_num [block, a, C19Pauli.basis]
  rw [corner_share_eq]
  change share (rest L (C19Pauli.basis 0)) _ _ = _
  rw [aligned_share L hv (a := a) (by norm_num [a,Direction.dot]) he _ (analyzer_unit θ φ) r hr]
  simp [a, Direction.dot, analyzer]

/-- Same state, same lattice, arbitrary azimuth and either corner embedding. -/
theorem benchmarks (b : Bool) (φ : ℝ) :
    let pair := fun θ => (cornerShare (prepared L 0) b (analyzer θ φ) 1,
      cornerShare (prepared L 0) b (analyzer θ φ) (-1))
    pair 0 = (1,0) ∧ pair (Real.pi/3) = (3/4,1/4) ∧
    pair (Real.pi/2) = (1/2,1/2) ∧ pair Real.pi = (0,1) := by
  intro pair
  have hp (θ : ℝ) : pair θ = ((1+Real.cos θ)/2,(1-Real.cos θ)/2) := by
    unfold pair
    rw [original L b θ φ 1 (by norm_num), original L b θ φ (-1) (by norm_num)]
    simp [sub_eq_add_neg]
  rw [hp, hp, hp, hp]
  norm_num [Real.cos_pi_div_three, Real.cos_pi_div_two, Real.cos_pi]

/-- The transverse pair present at the center of the original lab has
the same fractions, independently of its nonzero complex amplitude.
Only the polarization is identified. The two histories are distinct. -/
theorem central (a : ℝ) (c z : ℂ) (hz : z ≠ 0) (θ φ r : ℝ) (hr : r^2 = 1) :
    let v := Receiver.transverse ((lab a c z).psi 0)
    uniformCell2Density (filter2 (analyzer θ φ) r v) / uniformCell2Density v =
      (1 + r * Real.cos θ)/2 := by
  intro v
  have e : v = fun j => z * C19Pauli.basis 0 j := source _ _ _
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h 0
    exact hz (by simpa [e, C19Pauli.basis] using he)
  let d : Direction := ⟨-1,0,0⟩
  have he : Aligned d v := by
    intro j
    fin_cases j <;> norm_num [e, block, d, C19Pauli.basis]
  rw [(agreement 1 hv _ _ false).2, aligned_share 1 hv (a := d)
    (by norm_num [d,Direction.dot]) he _ (analyzer_unit θ φ) r hr]
  simp [d, Direction.dot, analyzer]

end C19Born.Angles
