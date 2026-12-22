import LeanBornRuleDerivation.ActionWeights
import LeanBornRuleDerivation.Evolution

/-! Per-site phase charge along a spatially uniform nonlinear history. -/
noncomputable section
namespace C19Born.Live
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open C19Pauli C19Born.Angles
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate

/-- Common transverse direction, arbitrary complex amplitude and live χ. -/
def flat (v : UniformCell2) (a : ℂ) (c : C3) : Field :=
  ⟨fun _ => Action.lift2 (fun j => a * v j), fun _ => c⟩

private theorem constant_lap (c : C3) (x : CubicSite) :
    lap (fun _ => c) x = 0 := by
  funext j
  simp [lap, scalarC19Laplacian]

theorem closes (h : ℝ) (v : UniformCell2) (a b : ℂ) (c d : C3) :
    ∃ (k : ℝ) (e : C3), next h (flat v a c) (flat v b d) = flat v (k*b-a) e := by
  let k := 2-h^2*(density d + density ((flat v b d).psi 0))
  have ha (x) : areaLap (flat v b d) x = 0 := constant_lap _ _
  have hc (x) : lap (flat v b d).chi x = 0 := constant_lap _ _
  refine ⟨k, (next h (flat v a c) (flat v b d)).chi 0, ?_⟩
  apply (State.mk.injEq ..).mpr
  constructor
  · funext x j
    simp only [gradP, ha]
    fin_cases j <;> simp [advance, k, flat, adj, c3Add, c3ScaleReal, Action.lift2] <;> ring
  · funext x
    change advance h _ _ (gradC (flat v b d) x) =
      advance h c d (gradC (flat v b d) 0)
    simp only [gradC, ha, hc]
    rfl

/-- Signed area of two consecutive complex amplitudes. -/
def turn (a b : ℂ) : ℝ := -(b * conj a).im

theorem preserves (k : ℝ) (a b : ℂ) : turn b (k*b-a) = turn a b := by
  simp [turn, Complex.mul_re, Complex.mul_im]
  ring

theorem orbit (h : ℝ) (v : UniformCell2) (a b : ℂ) (c d : C3) (n : ℕ) :
    let f := run h (flat v a c) (flat v b d)
    ∃ (s t : ℂ) (e g : C3), f n = flat v s e ∧ f (n+1) = flat v t g ∧
      turn s t = turn a b := by
  intro f
  induction n with
  | zero => exact ⟨a,b,c,d,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨s,t,e,g,hp,hq,ht⟩ := ih
    obtain ⟨k,w,hw⟩ := closes h v s t e g
    refine ⟨t,k*t-s,g,w,hq,?_,(preserves k s t).trans ht⟩
    change next h (f n) (f (n+1)) = _
    rw [hp,hq,hw]

/-- Discrete phase pairing on two consecutive layers. -/
def charge (h : ℝ) (p q : UniformCell2) : ℝ :=
  (-(∑ j, (q j * conj (p j)).im))/h

theorem kinetic (h : ℝ) (p q : UniformCell2) :
    charge h p q = (density (Action.phaseVelocity p q 1) -
      density (Action.phaseVelocity p q (-1))) / (4*h) := by
  rw [Action.phase_odd, charge]
  ring

theorem scaled (h : ℝ) (v : UniformCell2) (a b : ℂ) :
    charge h (fun j => a*v j) (fun j => b*v j) =
      turn a b / h * uniformCell2Density v := by
  simp [charge, turn, uniformCell2Density, Fin.sum_univ_succ,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Local transverse reading at the origin. -/
def read (f : Field) := Receiver.transverse (f.psi 0)

theorem read_flat (v : UniformCell2) (a : ℂ) (c : C3) :
    read (flat v a c) = fun j => a * v j := by
  funext j
  fin_cases j <;> rfl

/-- Both channels are evaluated on the same two layers. -/
def fraction (h : ℝ) (p q : Field) (u : Direction) (r : ℝ) :=
  charge h (filter2 u r (read p)) (filter2 u r (read q)) / charge h (read p) (read q)

theorem all_steps {h : ℝ} (hh : 0 < h) {v : UniformCell2} (hv : v ≠ 0)
    {a b : ℂ} (ht : 0 < turn a b) (c d : C3) :
    let f := run h (flat v a c) (flat v b d)
    FreelyEvolves h f ∧ ∀ n : ℕ,
      charge h (read (f n)) (read (f (n+1))) = turn a b / h * uniformCell2Density v ∧
      0 < charge h (read (f n)) (read (f (n+1))) ∧
      ∀ u : Direction, u.dot u = 1 →
        fraction h (f n) (f (n+1)) u 1 = Real.cos (angle (axis v) u / 2)^2 ∧
        fraction h (f n) (f (n+1)) u (-1) = Real.sin (angle (axis v) u / 2)^2 := by
  intro f
  refine ⟨free _ _ _, ?_⟩
  intro n
  obtain ⟨s,t,e,g,hp,hq,he⟩ := orbit h v a b c d n
  have hd : 0 < uniformCell2Density v := by
    simpa [uniformCell2Density, size, Fin.sum_univ_succ] using size_pos hv
  have hw := div_pos ht hh
  dsimp only [f]
  rw [hp,hq,read_flat,read_flat,scaled,he]
  refine ⟨rfl,mul_pos hw hd,?_⟩
  intro u hu
  have eq (r : ℝ) : fraction h (flat v s e) (flat v t g) u r = share (rest 1 v) u r := by
    rw [fraction,read_flat,read_flat,filter_scale,filter_scale,scaled,scaled,he,
      mul_div_mul_left _ _ hw.ne']
    exact (agreement 1 hv u r false).2
  rw [eq,eq]
  exact half_angle 1 v hv u hu

end C19Born.Live
