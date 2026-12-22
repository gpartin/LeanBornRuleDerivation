import LeanBornRuleDerivation.Overlap

/-! The analyzer depends only on its axis. The field histories are separate. -/
noncomputable section
namespace C19Born.Optics
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open C19Pauli C19Born.Angles
open LeanDirac (UniformCell2 uniformCell2Density)
open scoped ComplexConjugate

/-- The two fractions read from transverse intensities in one history. -/
def pair (h : ℝ) (p : Field) (v : UniformCell2) : ℝ × ℝ :=
  let f := run h p (pulse v)
  (meter p (f 2) 0 1, meter p (f 2) 2 3)

/-- No input or timestep enters the choice of references. -/
theorem analyzer_exists (u : Direction) (hu : u.dot u = 1) :
    ∃ p : Field, ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
      FreelyEvolves h (run h p (pulse v)) ∧
      0 < power p 0 ∧ 0 < power p 2 ∧ 0 < power (run h p (pulse v) 2) 4 ∧
      pair h p v = (share (rest 1 v) u 1, share (rest 1 v) u (-1)) := by
  let d : Direction := ⟨-u.x,-u.y,-u.z⟩
  have hd : d.dot d = 1 := by simpa [d, Direction.dot] using hu
  obtain ⟨s,hs,es⟩ := realize u hu
  obtain ⟨t,ht,et⟩ := realize d hd
  refine ⟨refs s t, ?_⟩
  intro h hh v hv
  obtain ⟨a,b,c,e,z⟩ := readings s t
  dsimp only at a b c e z
  refine ⟨free _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [power,a]
    exact size_pos hs
  · rw [power,c]
    exact size_pos ht
  · rw [power,response h _ v 4 (by decide),z]
    apply size_pos
    intro bad
    apply hv
    funext j
    have he := congrFun bad j
    simp only [Pi.zero_apply, sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (show (4*h^2:ℝ) ≠ 0 by positivity))
  · dsimp only [pair]
    rw [meter_angle hh _ hv hs (by decide) (by decide) a b z,
      meter_angle hh _ hv ht (by decide) (by decide) c e z,
      ← unique_axis hu hs es, ← unique_axis hd ht et,
      aligned_share 1 hv (axis_unit_of_input hv) (axis_aligned hv) u hu 1 (by norm_num),
      aligned_share 1 hv (axis_unit_of_input hv) (axis_aligned hv) u hu (-1) (by norm_num)]
    simp [d,Direction.dot]
    ring

/-- Agreement of three independent ways of evaluating the same polarization. -/
theorem combined (L : ℕ) [NeZero L] (u : Direction) (hu : u.dot u = 1) :
    ∃ p : Field, ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
      ∀ {a b : ℂ}, 0 < Live.turn a b → ∀ c d : C3,
      let f := run h (Live.flat v a c) (Live.flat v b d)
      let θ := angle (axis v) u
      let Q := actionCharge (rest L v)
      FreelyEvolves h f ∧ FreelyEvolves h (run h p (pulse v)) ∧
      pair h p v = (Real.cos (θ/2)^2, Real.sin (θ/2)^2) ∧
      pair h p v = (componentCharge L v u 1 / Q, componentCharge L v u (-1) / Q) ∧
      ∀ n : ℕ, pair h p v = (Live.fraction h (f n) (f (n+1)) u 1,
        Live.fraction h (f n) (f (n+1)) u (-1)) := by
  obtain ⟨p,hp⟩ := analyzer_exists u hu
  refine ⟨p, ?_⟩
  intro h hh v hv a b ht c d f θ Q
  obtain ⟨hf,live⟩ := Live.all_steps hh hv ht c d
  obtain ⟨hg,_,_,_,eq⟩ := hp hh hv
  obtain ⟨_,_,ep,em,_⟩ := weights_from_action L v hv u hu
  obtain ⟨sp,sm⟩ := half_angle 1 v hv u hu
  rw [sp,sm] at eq
  refine ⟨hf,hg,eq,eq.trans (Prod.ext ep.symm em.symm),?_⟩
  intro n
  obtain ⟨lp,lm⟩ := (live n).2.2 u hu
  exact eq.trans (Prod.ext lp.symm lm.symm)

/-- The charge is the odd kinetic response using the actual forward difference. -/
theorem discrete_charge (h : ℝ) (p q : UniformCell2) :
    let v := fun j => (q j - p j) / (h : ℂ)
    Live.charge h p q =
      (density (Action.phaseVelocity p v 1) - density (Action.phaseVelocity p v (-1))) / 4 := by
  intro v
  have e := Live.kinetic 1 p v
  rw [mul_one] at e
  rw [← e]
  simp [Live.charge, v, Fin.sum_univ_succ, Complex.mul_im]
  ring

/-- Any solution with these first two layers has the same positive charge
and the same angular fractions. The canonical quarter turn witnesses existence. -/
theorem arbitrary_solution {h : ℝ} (hh : 0 < h) {v : UniformCell2} (hv : v ≠ 0)
    {a b : ℂ} (ht : 0 < Live.turn a b) {c d : C3}
    {f : ℕ → Field} (hf : FreelyEvolves h f)
    (hp : f 0 = Live.flat v a c) (hq : f 1 = Live.flat v b d)
    (u : Direction) (hu : u.dot u = 1) (n : ℕ) :
    0 < Live.charge h (Live.read (f n)) (Live.read (f (n+1))) ∧
    Live.fraction h (f n) (f (n+1)) u 1 = Real.cos (angle (axis v) u / 2)^2 ∧
    Live.fraction h (f n) (f (n+1)) u (-1) = Real.sin (angle (axis v) u / 2)^2 := by
  rw [unique_run hf, hp, hq]
  obtain ⟨_,pos,eq⟩ := (Live.all_steps hh hv ht c d).2 n
  exact ⟨pos,eq u hu⟩

theorem positive_example : Live.turn 1 (-Complex.I) = 1 := by
  simp [Live.turn]

end C19Born.Optics
