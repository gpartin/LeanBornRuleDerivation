import LeanBornRuleDerivation

open Lean Elab Command C19Born

#check C19Born.Memory.two_contacts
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
