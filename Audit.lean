import LeanBornRuleDerivation

open Lean Elab Command C19Born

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
      (``preparations, [``C19Pauli.Contact.reference_spin]),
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
