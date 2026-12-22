# LeanBornRuleDerivation

**v0.2.0 · Deterministic spin detection in the V3.7 C19 model**

Does a sideways spin measurement give one definite result per trial and equal counts over many trials? We separated four questions in Lean.

| Question | Result | Proof |
|---|---|---|
| Does the central input split evenly between the two transverse projections? | Yes. Each squared projection is half the input's squared norm. | [central_halves](LeanBornRuleDerivation/Apparatus.lean) |
| Do identical opposed arms select a single winner? | No in this preparation. Both arms respond and remain tied at every update. | [joint_detector](LeanBornRuleDerivation.lean) |
| Does retained memory break the tie? | No for this matched lab, even with two separate responses. Strict winners total zero on each side for any number of readings. | [two_contacts](LeanBornRuleDerivation/Contacts.lean) and [diagnostic](LeanBornRuleDerivation/Records.lean) |
| Does varying the phase guarantee equal counts for a deterministic reset detector? | No. Even distinct phases can give the same answer on every trial. | [no_universal_half](LeanBornRuleDerivation/Trials.lean) |

**The Born rule remains open.** Equal weights in a single field do not tell us which arm records an event or how often that arm wins. No probability measure, noise, threshold, collapse or tie breaker enters the evolution.

## A single experiment

[The update](LeanBornRuleDerivation/Evolution.lean) follows from the first variation of the pinned V3.7 incident potential for arbitrary test directions. Two input layers uniquely determine every later field. Both Ψ and χ are complex triples and both evolve on the infinite lattice. See [the derivation plan](STAGES.md) for versions, units and scope.

We chose a local transverse input (w, 0) and two opposed Pauli reference preparations (a, a) and (a, −a) on neighboring sites. Choose nonzero reference amplitudes for an active apparatus. A common third Ψ component can populate every site initially. χ starts axial on both layers. The amplitudes on the two layers are independent. This is a local polarization test. No propagating electron, persistent background, macroscopic pointer or physical detector calibration is assumed to have been derived.

[Arrival](LeanBornRuleDerivation/Arrival.lean) compares two histories differing only in the central transverse input on the second layer. The first component of Ψ at **each** arm changes on the next layer by exactly **4 h² w**, nonzero for nonzero h and w. This is a change in complex amplitude. It does not imply that the intensity difference from the control is always nonzero.

[Mirror](LeanBornRuleDerivation/Mirror.lean) inverts the lattice and reverses the second internal component of both fields. This swaps the arms and the two projections while leaving the starting state unchanged. The full update commutes with that operation, so uniqueness preserves the symmetry forever. The two opposed strengths and the corresponding local field densities stay equal. Any deterministic rule that reports left or right and must swap its answer under this operation would have to reverse its answer on exactly the same history. This obstruction requires exact symmetry and label exchange.

## Keeping both layers between contacts

[Memory](LeanBornRuleDerivation/Memory.lean) proves that continuing from **any** two consecutive layers gives exactly the original future. The proof uses the actual two-field update. There is no additional bit storing a result.

Reflect the lattice through the plane between the arms and flip the second internal component of Ψ and χ. A beam on that plane can come from just one direction. This transformation preserves the action-derived evolution. On an initially matched pair of layers, every later pair stays matched. A record rule can inspect the entire trajectory and the trial index. If swapping the lab exchanges up and down, the only possible record on such a trajectory is unresolved. This holds even for history-dependent timing. No threshold is chosen.

[Contacts](LeanBornRuleDerivation/Contacts.lean) checks that the tie can coexist with two distinct nonzero arrivals. Both inputs are present in the initial data. They are local field disturbances, not independently prepared, separated Dirac electrons. Starting from layers 0 and 1, remove only one input at a time to compute each contrast in Ψ component 0 at the positive arm.

| Input | First changed layer at the arm | Exact amplitude contrast |
|---|---|---|
| Central amplitude w on layer 1 | 2 | 4 h² w |
| Off-center amplitude t at (0,1,0) on layer 0 | 3 | −(2 h² / 19²) conjugate(χ at arm) χ at input × t |

The χ factors are component 2 on layer 2, after the first response. The lag and negative sign come from the stored previous layer. The edge term uses the original C19 weight. The nonzero result holds for nonzero w and t at every sufficiently small positive step for each fixed preparation. Symmetry and the counting result hold for every step. Removing an input is a separate control history. The main trajectory evolves uninterrupted.

[Records](LeanBornRuleDerivation/Records.lean) tests strict wins of the Pauli strengths at any sequence of observation times. **Zero up and zero down** means every trial is unresolved. The fraction among resolved trials is undefined. The earlier reset argument is unnecessary here.

The reverse update gives a useful restriction. Exact exchange symmetry of the full two-layer state at any finite time is equivalent to symmetry at the start. An initially asymmetric state can still give locally tied readings or lose its local imbalance to the environment. The theorem concerns the full infinite lattice.

## Counting reset trials

Allow arbitrary fixed preparation maps from a phase to both initial layers and an arbitrary deterministic binary readout of the whole free history. Even an asymmetric reset detector is covered. Among infinitely many distinct phases of the form (n + i)/(n − i), at least one answer occurs infinitely often. Restricting to those phases gives an infinite sequence with a constant record. Its observed fraction stays at zero or one. This is a counterexample to a guarantee for every sequence. It makes no claim about typical sequences or the sequence generated by any particular physical source.

## Reproduce

With the pinned Lean toolchain and Python 3, run

```sh
python verify.py
```

The verifier builds the library, audits all local compiled declarations for axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and checks required dependencies. [C19Core](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481) and [Pauli](https://github.com/gpartin/LeanPauliDerivation/tree/4d6ca526f85882fa2899958dbd1c8ad18bd9f071) are pinned by commit. See [audit tool notices](THIRD_PARTY_NOTICES.md).

## Open measurement problem

**Issue** — Single outcomes and their long-run relative frequencies remain underived.

**Why it matters** — A channel weight alone cannot establish a sequence of exclusive records.

**Symptoms** — The matched arms respond identically. A general fixed reset protocol permits a constant answer on distinct inputs.

**Expected symptoms** — A physical preparation would give one persistent record per trial and a derived count limit for repeated preparations.

**Root cause** — Exact exchange symmetry survives every free update. Separately, a binary partition alone places no restriction on which phases the source visits.

**Corrective action** — Use a physically motivated, independently prepared asymmetric detector state. Derive whether its imbalance changes sign or persists across contacts and whether it produces stable exclusive records. Bound the counts on that same trajectory without assigning a sign distribution. For the general Born rule the result would also have to track unequal weights.
