import LeanBornRuleDerivation

open Lean Elab Command C19Born

#check C19Born.Memory.two_contacts
#check C19Born.Memory.equal_weights_no_wins
#print axioms C19Born.Memory.equal_weights_no_wins
#check C19Born.Memory.symmetry_iff
#print axioms C19Born.Memory.two_contacts
#print axioms C19Born.Memory.diagnostic
#check LeanDirac.periodic_positive_native_packet_charge
#check C19Born.Angles.all_axes
#check C19Born.Angles.central
#check C19Born.Angles.benchmarks
#check C19Born.Angles.weights_from_action
#print axioms C19Born.Angles.all_axes
#print axioms C19Born.Angles.weights_from_action
#print axioms C19Born.Angles.benchmarks
#check joint_detector
#check no_universal_half
#check preparations
#print axioms joint_detector
#print axioms no_universal_half

-- LeanPool #1497, fb60148da8353a094ea6c0f78b6ca5def49abaf7.
-- Typecheck the eight submission statements directly against the source.
-- These examples neither import the port nor add library theorems.
section LeanPoolParity
open LeanDirac (UniformCell2 uniformCell2Density)
open LeanEinstein.Stage1 LeanEinstein.V37Substrate
open C19Pauli C19Born C19Born.Angles Filter

example :
    ∀ (u : Direction), u.dot u = 1 → ∀ v p m : UniformCell2,
      Split u v p m ↔ p = filter2 u 1 v ∧ m = filter2 u (-1) v :=
  _root_.C19Born.Angles.unique_split

example :
    ∀ (L : ℕ) [NeZero L] (v : UniformCell2), v ≠ 0 → ∀ u : Direction, u.dot u = 1 →
      let θ := angle (axis v) u
      let Q := actionCharge (rest L v)
      let plus := componentCharge L v u 1
      let minus := componentCharge L v u (-1)
      0 < Q ∧ plus + minus = Q ∧
      plus / Q = Real.cos (θ / 2) ^ 2 ∧ minus / Q = Real.sin (θ / 2) ^ 2 ∧
      ∀ b : Bool, cornerShare (rest L v) b u 1 = plus / Q ∧
                  cornerShare (rest L v) b u (-1) = minus / Q :=
  _root_.C19Born.Angles.weights_from_action

example :
    ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
      ∀ {a b : ℂ}, 0 < Live.turn a b → ∀ c d : C3,
      let f := run h (Live.flat v a c) (Live.flat v b d)
      FreelyEvolves h f ∧ ∀ n : ℕ,
        Live.charge h (Live.read (f n)) (Live.read (f (n + 1))) =
          Live.turn a b / h * uniformCell2Density v ∧
        0 < Live.charge h (Live.read (f n)) (Live.read (f (n + 1))) ∧
        ∀ u : Direction, u.dot u = 1 →
          Live.fraction h (f n) (f (n + 1)) u 1 = Real.cos (angle (axis v) u / 2) ^ 2 ∧
          Live.fraction h (f n) (f (n + 1)) u (-1) = Real.sin (angle (axis v) u / 2) ^ 2 :=
  _root_.C19Born.Live.all_steps

example :
    ∀ (L : ℕ) [NeZero L] (u : Direction), u.dot u = 1 →
      ∃ p : C19Born.Field, ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
        ∀ {a b : ℂ}, 0 < Live.turn a b → ∀ c d : C3,
        let f := run h (Live.flat v a c) (Live.flat v b d)
        let θ := angle (axis v) u
        let Q := actionCharge (rest L v)
        FreelyEvolves h f ∧ FreelyEvolves h (run h p (Optics.pulse v)) ∧
        Optics.pair h p v = (Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2) ∧
        Optics.pair h p v = (componentCharge L v u 1 / Q, componentCharge L v u (-1) / Q) ∧
        ∀ n : ℕ, Optics.pair h p v = (Live.fraction h (f n) (f (n + 1)) u 1,
          Live.fraction h (f n) (f (n + 1)) u (-1)) :=
  _root_.C19Born.Optics.combined

example :
    ∀ {h : ℝ} {f : ℕ → C19Born.Field}, FreelyEvolves h f → ∀ k : ℕ,
      (Memory.swap (f k) = f k ∧ Memory.swap (f (k + 1)) = f (k + 1)) ↔
      (Memory.swap (f 0) = f 0 ∧ Memory.swap (f 1) = f 1) :=
  _root_.C19Born.Memory.symmetry_iff

example :
    ∀ (a d : ℝ) (b c z w t : ℂ), w ≠ 0 → t ≠ 0 →
      ∀ {read : Memory.Read}, Memory.FairLabels read →
      ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
        let p := lab a b z
        let q := lab d c w
        let f := run h (Memory.mark p t) q
        let firstOff := run h (Memory.mark p t) (lab d c 0)
        let secondOff := run h p q
        FreelyEvolves h f ∧
        (f 2).psi arm 0 ≠ (firstOff 2).psi arm 0 ∧
        (f 2).psi arm = (secondOff 2).psi arm ∧
        (f 2).chi = (secondOff 2).chi ∧
        (f 3).psi arm 0 ≠ (secondOff 3).psi arm 0 ∧
        (∀ k n, run h (f k) (f (k + 1)) n = f (k + n)) ∧
        (∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1)) ∧
        (∀ n, read f n = none) ∧ ∀ side N, Memory.counts read f side N = 0 :=
  _root_.C19Born.Memory.two_contacts

example :
    ∀ (a d : ℝ) (b c z w t : ℂ), w ≠ 0 → t ≠ 0 → ∀ sample : ℕ → ℕ,
      ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
        let p := lab a b z
        let q := lab d c w
        let f := run h (Memory.mark p t) q
        FreelyEvolves h f ∧
        (∀ r : ℝ, r ^ 2 = 1 → strength (f 1) 0 r = Complex.normSq w / 2) ∧
        0 < Complex.normSq w / 2 ∧
        (f 2).psi arm 0 ≠ (run h (Memory.mark p t) (lab d c 0) 2).psi arm 0 ∧
        (f 3).psi arm 0 ≠ (run h p q 3).psi arm 0 ∧
        (∀ n, Memory.stronger sample f n = none) ∧
        ∀ side N, Memory.counts (Memory.stronger sample) f side N = 0 :=
  _root_.C19Born.Memory.equal_weights_no_wins

example :
    ∀ (h : ℝ) (p q : ℂ → C19Born.Field) (read : (ℕ → C19Born.Field) → Bool),
      ∃ z : ℕ → ℂ, Function.Injective z ∧ (∀ n, Complex.normSq (z n) = 1) ∧
        (∀ n, FreelyEvolves h (run h (p (z n)) (q (z n)))) ∧
        ¬ Tendsto (C19Born.rate fun n => read (run h (p (z n)) (q (z n)))) atTop (nhds (1 / 2)) :=
  _root_.C19Born.no_universal_half
end LeanPoolParity

run_cmd do
  let env ← getEnv
  for h : idx in *...env.header.moduleNames.size do
    let mod := env.header.moduleNames[idx]
    if (`LeanBornRuleDerivation).isPrefixOf mod then
      let decls := env.header.moduleData[idx]!.constNames
      for n in decls do
        unless (env.find? n).isSome do throwError "missing declaration {n}"
        for ax in (← Lean.collectAxioms n) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{n} depends on unapproved axiom {ax}"
      logInfo m!"AUDITED_MODULE {mod}"

run_cmd do
  let env ← getEnv
  for (root, required) in [(``joint_detector, [``LeanEinstein.v37_site_slope,
      ``LeanEinstein.Stage1.incident_is_native, ``gradient, ``unique_step, ``mirror_next,
      ``response, ``all_times, ``exchange, ``no_exclusive_record, ``C19Pauli.filter2,
      ``C19Pauli.Receiver.side_power]),
      (``C19Born.Memory.equal_weights_no_wins, [``C19Born.Memory.two_contacts,
        ``C19Born.Memory.stronger_labels, ``C19Born.central_halves]),
      (``C19Born.Memory.two_contacts, [``C19Born.Memory.retained_counts,
        ``C19Born.Memory.retained, ``C19Born.Memory.persistent, ``C19Born.Memory.swap_next,
        ``C19Born.Memory.lag, ``C19Born.Memory.live, ``C19Born.Memory.edge_response,
        ``response, ``free, ``unique_run, ``LeanEinstein.v37_site_slope]),
      (``C19Born.Memory.diagnostic, [``C19Born.Memory.symmetry_iff,
        ``C19Born.Memory.backwards, ``C19Born.Memory.stronger_labels, ``C19Born.Memory.silent]),
      (``C19Born.Angles.weights_from_action, [``C19Born.Angles.charge_at_rest,
        ``C19Born.Angles.half_angle, ``C19Born.Angles.axis_aligned, ``C19Born.Angles.axis_unit_of_input,
        ``C19Pauli.angular_share, ``C19Pauli.exhaust_action, ``C19Pauli.action_charge_eq,
        ``C19Pauli.Action.action_odd, ``LeanEinstein.V37Substrate.action,
        ``LeanDirac.periodic_positive_native_packet_charge, ``C19Pauli.corner_share_eq]),
      (``C19Born.Angles.all_axes, [``C19Born.Angles.realize, ``C19Pauli.share_rephase,
        ``C19Pauli.measured_weight, ``C19Born.Angles.aligned_share]),
      (``C19Born.Angles.benchmarks, [``C19Born.Angles.original, ``C19Born.Angles.aligned_share]),
      (``C19Born.Angles.central, [``C19Born.source, ``C19Born.Angles.agreement]),
      (``preparations, [``C19Pauli.Contact.reference_spin]),
      (``C19Born.Angles.unique_split, [``C19Born.Angles.forced, ``C19Pauli.block]),
      (``C19Born.Optics.discrete_charge, [``C19Born.Live.kinetic, ``C19Pauli.Action.phase_odd]),
      (``C19Born.Optics.arbitrary_solution, [``unique_run, ``unique_step, ``C19Born.Live.all_steps]),
      (``C19Born.Live.kinetic, [``C19Pauli.Action.phase_odd]),
      (``C19Born.Live.all_steps, [``C19Born.Live.closes, ``C19Born.Live.preserves,
        ``C19Born.Live.scaled, ``free, ``gradient, ``C19Born.Angles.agreement]),
      (``C19Born.Optics.combined, [``C19Born.Optics.analyzer_exists,
        ``C19Born.Optics.meter_angle, ``C19Born.Optics.response, ``C19Born.Optics.overlap_angle,
        ``C19Born.Angles.unique_axis, ``C19Born.Live.all_steps, ``C19Born.Angles.weights_from_action,
        ``LeanEinstein.v37_site_slope, ``LeanEinstein.V37Substrate.action]),
      (``no_universal_half, [``free, ``distinct_inputs, ``Finite.exists_infinite_fiber, ``no_half])] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then todo := d :: todo
    for k in required do
      unless seen.contains k do throwError "{root} no longer uses {k}"
    logInfo m!"Verified dependencies of {root} ({required.length} required links)"

#check C19Born.PhyslibComparison.imported_born_weights
#print axioms C19Born.PhyslibComparison.imported_born_weights
#check C19Born.PhyslibComparison.unequal_independent_weights
#print axioms C19Born.PhyslibComparison.unequal_independent_weights

#check C19Born.TauCetiComparison.native_charge_to_ray
#print axioms C19Born.TauCetiComparison.native_charge_to_ray
#check C19Born.TauCetiComparison.complete_probability_mass
#print axioms C19Born.TauCetiComparison.complete_probability_mass
#check C19Born.TauCetiComparison.native_charge_range
#print axioms C19Born.TauCetiComparison.native_charge_range
#check C19Born.TauCetiComparison.native_charge_zero_iff
#print axioms C19Born.TauCetiComparison.native_charge_zero_iff
#check C19Born.TauCetiComparison.native_charge_one_iff
#print axioms C19Born.TauCetiComparison.native_charge_one_iff
#check C19Born.TauCetiComparison.unequal_native_ray_weights
#print axioms C19Born.TauCetiComparison.unequal_native_ray_weights

run_cmd do
  let env ← getEnv
  for (root, required) in [(``C19Born.TauCetiComparison.native_charge_to_ray, [``C19Born.Angles.charge_at_rest, ``C19Born.Angles.componentCharge, ``Projectivization.rayTransitionProbability_mk, ``LeanEinstein.V37Substrate.action]),
      (``C19Born.TauCetiComparison.native_charge_range, [``Projectivization.rayTransitionProbability_nonneg, ``Projectivization.rayTransitionProbability_le_one]),
      (``C19Born.TauCetiComparison.native_charge_zero_iff, [``Projectivization.rayTransitionProbability_mk_eq_zero_iff]),
      (``C19Born.TauCetiComparison.native_charge_one_iff, [``Projectivization.rayTransitionProbability_eq_one_iff]),
      (``C19Born.TauCetiComparison.unequal_native_ray_weights, [``C19Born.TauCetiComparison.native_charge_to_ray]),
      (``C19Born.TauCetiComparison.native_ray_angle, [``Projectivization.rayTransitionProbability_mk, ``C19Born.Angles.axis]),
      (``C19Born.TauCetiComparison.native_charge_to_reference_ray, [``C19Born.Angles.component_ratio, ``C19Born.Angles.aligned_share, ``C19Born.TauCetiComparison.native_ray_angle]),
      (``C19Born.TauCetiComparison.complex_reference_witness, [``C19Born.TauCetiComparison.native_charge_to_reference_ray])] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then todo := d :: todo
    for k in required do
      unless seen.contains k do throwError "{root} no longer uses {k}"
    logInfo m!"Verified independent target dependencies of {root}"

#check C19Born.TauCetiComparison.native_ray_angle
#print axioms C19Born.TauCetiComparison.native_ray_angle
#check C19Born.TauCetiComparison.native_charge_to_reference_ray
#print axioms C19Born.TauCetiComparison.native_charge_to_reference_ray
#check C19Born.TauCetiComparison.complex_reference_witness
#print axioms C19Born.TauCetiComparison.complex_reference_witness

#check C19Born.MathlibProjectionComparison.positive_filter_eq
#print axioms C19Born.MathlibProjectionComparison.positive_filter_eq
#check C19Born.MathlibProjectionComparison.negative_filter_eq
#print axioms C19Born.MathlibProjectionComparison.negative_filter_eq
#check C19Born.MathlibProjectionComparison.independent_projection_pair
#print axioms C19Born.MathlibProjectionComparison.independent_projection_pair
#check C19Born.MathlibProjectionComparison.independent_norm_partition
#print axioms C19Born.MathlibProjectionComparison.independent_norm_partition
#check C19Born.MathlibProjectionComparison.native_charge_to_projector_norms
#print axioms C19Born.MathlibProjectionComparison.native_charge_to_projector_norms
#check C19Born.MathlibProjectionComparison.independent_projector_ray_probabilities
#print axioms C19Born.MathlibProjectionComparison.independent_projector_ray_probabilities

run_cmd do
  let env ← getEnv
  for (root, required) in [(``C19Born.MathlibProjectionComparison.positive_filter_eq, [``Submodule.starProjection_singleton, ``C19Born.Angles.axis]),
      (``C19Born.MathlibProjectionComparison.negative_filter_eq, [``Submodule.starProjection_add_starProjection_orthogonal]),
      (``C19Born.MathlibProjectionComparison.independent_projection_pair, [``Submodule.isSymmetricProjection_starProjection, ``Submodule.starProjection_add_starProjection_orthogonal]),
      (``C19Born.MathlibProjectionComparison.independent_norm_partition, [``Submodule.norm_sq_eq_add_norm_sq_starProjection]),
      (``C19Born.MathlibProjectionComparison.native_charge_to_projector_norms, [``C19Born.Angles.component_ratio, ``C19Born.Angles.agreement]),
      (``C19Born.MathlibProjectionComparison.independent_projector_ray_probabilities, [``C19Born.TauCetiComparison.native_charge_to_reference_ray, ``C19Born.MathlibProjectionComparison.native_charge_to_projector_norms])] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then todo := d :: todo
    for k in required do
      unless seen.contains k do throwError "{root} no longer uses {k}"
    logInfo m!"Verified independent operator dependencies of {root}"

#check C19Born.MathlibProjectionComparison.coordinate_native_outcomes
#print axioms C19Born.MathlibProjectionComparison.coordinate_native_outcomes
#check C19Born.MathlibProjectionComparison.coordinate_projection_probability
#print axioms C19Born.MathlibProjectionComparison.coordinate_projection_probability
