# Born rule research v0.1.0

Use Lean 4.36.0 and C19Core 256162ba4119650411258c4776638458ad21a481
unchanged. Test the V3.7 action in complex triples on the infinite cubic
lattice with six faces weighted 2 and twelve edges weighted 1, χ₀ = 19,
B = 1, and ℏ = 1. Use both input layers and arbitrary real step h, with
h > 0 for physical use. No finite-box boundary, random seed, or tolerance.

1. **Existence and uniqueness.** Import LeanEinstein.v37_site_slope,
   spring_empty_force_pair, Stage1.incident_is_native and Stage1.FreelyEvolves.
   Recover the complete one-step map on both complex triples by duality
   against arbitrary test directions. Compare any two histories with the
   same two starting layers. Dent.native_step in the separate dark matter
   work covers a restricted subspace. Do not impose that restriction.
2. **One apparatus.** Import LeanPauliDerivation
   4d6ca526f85882fa2899958dbd1c8ad18bd9f071. Its Contact.reference_spin and
   Receiver.first_response identify two side preparations and the scope of
   the first update. Contact.common_input compares separate preparations.
   Put opposite references on two sites in one history. Test arm exchange
   under spatial inversion and a component sign flip, for both fields and
   all updates. Require exclusive, persistent records for a single outcome.
3. **Counts.** Pauli's Contact.paired_counts assumes a paired population
   and no ties. Test whether any reproducible binary readout on full histories
   forces equal frequencies without either assumption. Include repeated
   initial states and preserve the difference between channel weights and
   records. The Dirac pointwise density counterexample precludes substituting
   integrated weights for a local detection.

## v0.2.0 · Continuing detector memory

Use the same pinned providers, coefficients, units and lattice as above. At
Born revision 5231264b102f002156e7f89bbd4efee2e8025807 reuse free, unique_run,
response and the Pauli strength from the first three stages. Generalize
mirror_run to reflection in the plane between the arms so the source can
lie on just one side along the beam. The previous joint_detector has one
central input. no_universal_half uses resets and cannot establish counts
on a continuing history. Pauli Contact.paired_counts requires a pairing
and a strict winner. Neither is a premise here.

4. **Retained memory.** Prove equal records under reflection throughout one
   free history, including arbitrary streams prepared on the central plane.
   Separate two signals in the initial data. Compare each with its removal
   at the same time in an otherwise identical history. Prove actual arrival
   at distinct updates with live χ. Keep both layers for any later readout.
5. **Outcomes and counts.** Test any arm-exchanging decision with a possible
   null record, even with history-dependent sampling. Count exclusive records
   per attempt. Check asymmetric prior states separately from symmetric ones.
   No trial probabilities, changes to the action or detector forcing.

## v0.3.0 · Angular weights

6. **Prepare the state before choosing the analyzer.** Keep V3.7 and the
   exact Core and Pauli revisions above. At Born acc221df2d854f93725e71325f98fdb86421a860
   the new task concerns weights alone. Use the Pauli positive-frequency
   periodic sector at zero momentum, arbitrary nonzero transverse complex
   pair, axial χ and ℏ = 1. Derive its unit polarization and sharp reading.
   Construct a preparation for each axis, including both poles.
7. **Derive and check the angular law.** Import Pauli angular_share,
   measured_weight, exhaust_action, corner_share_eq and share_rephase.
   Compare both corner copies and the action-normalized spin channels.
   Recover the squared half-angle law and exact examples on one preparation.
   Exclude mixed frequencies as required by LeanDirac.uniform_native_noether_is_not_arbitrary_dirac_density
   at 3dea633b9ffa47e35a7635211b951ea493977ada. Keep the limits of
   same_weight_decision and Memory.two_contacts intact. No detector records
   or probabilities are hypotheses here.

8. **Check the square using action charges.** Apply the same V3.7
   actionCharge to the input and separately to its two linear components.
   Use Pauli action_charge_eq and Dirac periodic_positive_native_packet_charge
   at the pins above to derive their normalized relation to the projections.
   Test additivity on those orthogonal components including zero channels.
   This is a readout calculation. The field update contains no filter.

## v0.4.0 · Live charge, unique analysis and detector intensity

At Born d084829266a6b7b1f13e3580eb361b6866cb2d6e reuse Evolution.free,
unique_run, Angles.weights_from_action, charge_at_rest, axis_aligned,
realize and agreement. Use the same pinned Core 256162ba4119650411258c4776638458ad21a481
and Pauli 4d6ca526f85882fa2899958dbd1c8ad18bd9f071. Use Pauli filter_scale
and the exact complex block. Keep the mixed-frequency and pointwise
counterexamples from Dirac 3dea633b9ffa47e35a7635211b951ea493977ada.


9. Prove charge conservation directly on two consecutive layers of the
   free uniform history on the infinite C19 lattice. Use per-site pairing
   and compare its fractions to periodic rest data. Do not identify the
   backgrounds or replace a discrete velocity by a continuum derivative.
10. Derive uniqueness of both eigencomponents by linear reconstruction
    and of the preparation direction from a nonzero spinor.
11. Test a separate nonuniform preparation with transverse references on
    four faces and a blank face. Derive the two quadratures from intensity
    changes and compare the measured fractions for a single incident
    polarization against the charges. Do not feed the diagnostic back
    into either equation or infer click frequencies from it.

## v0.4.1 · Detector result and LeanPool parity

12. At source `08d5120fe813f947bc132ff80fb23327c572aada`, combine
    `Memory.two_contacts`, `Memory.stronger_labels` and `central_halves`
    in one history as in LeanPool #1497 at
    `fb60148da8353a094ea6c0f78b6ca5def49abaf7`. Use the same nonzero
    inputs, both starting layers and every sampling schedule. Preserve the
    restriction to sufficiently small nonzero steps for the joint result.
    Keep the Core and Pauli pins above. Check the eight submission statements
    against source declarations without importing LeanPool.
13. Distinguish the uniform history (each initial χ layer spatially constant,
    with possibly different values) from the prescribed probe and the
    exchange-symmetric detector. Retain the reset counterexample as a
    corollary of the infinite pigeonhole principle.


## Reviewed dependency update

The historical revisions above document the starting derivation. The current Lake lock uses the merged shared dynamics in C19Core and the reviewed Pauli directional proof library. The underlying V3.7 action and all stated premises are unchanged.
