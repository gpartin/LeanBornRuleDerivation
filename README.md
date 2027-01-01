# LeanBornRuleDerivation

**v0.4.1 · Exact spin weights and deterministic detector tests in V3.7**

## What the new theorems establish

[Unique](LeanBornRuleDerivation/Unique.lean) proves that each nonzero transverse input has one positive preparation axis. Given a unit analyzer, reconstruction and the two opposite half-spin eigenvalues force both components. This uses the existing cubical spin operator. It does not prove that every instrument must implement that operator.

[`Live.all_steps`](LeanBornRuleDerivation/Live.lean) starts with spatially uniform Ψ and χ on **each of the two initial layers**. The transverse Ψ amplitudes are multiples of the same nonzero pair. Each layer has a constant χ triple, and those two triples may differ. Both fields evolve. Uniformity makes the spatial differences vanish. A real multiplier in the update preserves the signed area of successive amplitudes. With a positive step and positive starting area, the local charge stays positive and both fractions persist at every update. [Bridge](LeanBornRuleDerivation/Bridge.lean) identifies that charge with the odd kinetic response using the actual forward difference. The theorem covers every free history with those initial layers. No claim of nonlinear stability or propagation follows.

[Arms](LeanBornRuleDerivation/Arms.lean) and [Overlap](LeanBornRuleDerivation/Overlap.lean) use a separate, nonuniform experiment. On the first layer, prepare two references for each spin direction, a quarter turn apart, and leave a fifth face blank. The second layer contains a prescribed single-site Ψ pulse. Both layers start with axial χ. The native update supplies the same signal factor 4h² at each face. The blank and two intensity differences recover the real and imaginary parts of a complex overlap. The meter sums their squares and divides by the measured reference and blank powers. Lean proves both denominators are positive for nonzero input and h > 0. The meter analyzes the field after the update.

[combined](LeanBornRuleDerivation/Bridge.lean) compares three settings at the same polarization. They are the periodic rest readout, a uniform nonlinear trajectory and a one-update face experiment. Their fractions agree for every nonzero input and every unit analyzer. The detector never calls the spin filter to compute an intensity. No angle law, fitted coefficient or outcome rule is passed to the field evolution.

See [the adversarial review](REVIEW.md) for the assumptions and the limit of the probability claim.

## What changes when the analyzer turns?

Lean derives the two spin-½ Born weights for every relative angle θ in the positive-frequency rest sector. The plus fraction is **cos²(θ/2)** and the minus fraction is **sin²(θ/2)**. No random phase, probability law or fitted angle factor enters the proof.

| Angle from the prepared spin | Plus weight | Minus weight |
|---|---:|---:|
| 0° | 1 | 0 |
| 60° | 3/4 | 1/4 |
| 90° | 1/2 | 1/2 |
| 180° | 0 | 1 |

The [benchmarks](LeanBornRuleDerivation/Angles.lean) use one fixed input, either eight-corner embedding, any azimuth and any positive periodic lattice size. The direction is an axis in the existing cubical spin readout. The lattice itself does not have to be rotated.

### Where the square comes from

1. [Polarization](LeanBornRuleDerivation/Polarization.lean) derives the unit spin direction of any nonzero pair of complex rest amplitudes. It also constructs an input for every specified direction, independently of the analyzer.
2. [Rest](LeanBornRuleDerivation/Rest.lean) proves the opposite projection vanishes along that input's axis and recovers a sharp reading from the V3.7 normalization. This supplies the sharpness hypothesis of Pauli's existing `angular_share` theorem.
3. [Angles](LeanBornRuleDerivation/Angles.lean) derives the half-angle formula. Both eight-corner copies, the local transverse projection fraction and the integrated positive-frequency readout agree. The normalized fractions are unchanged by common phase rotations of the input.
4. [ActionWeights](LeanBornRuleDerivation/ActionWeights.lean) evaluates the same action-derived phase charge on the original input and each linearly projected component. For a rest amplitude v the charge is the positive rest frequency times the sum of squared component magnitudes. The common frequency cancels in the ratios. The two component charges add exactly to the original, including when one vanishes. This calculation uses the existing spin projections and selects phase charge as the quantity to compare. It does not establish a unique detector readout.

**Scope.** These are weights of a spin decomposition. Identifying them with the probabilities of individual records is an additional physical claim. The theorem concerns the positive-frequency, zero-momentum readout with axial χ on a finite periodic lattice. It does not assume the same charge identity for arbitrary mixtures of frequency signs. The local lab calculation identifies the initial transverse polarization only. It does not identify a periodic rest mode with the full infinite-lattice detector history.

## What happens in a detector?

Does a sideways spin measurement give one definite result per trial and equal counts over many trials?

| Question | Result | Proof |
|---|---|---|
| Does the central input split evenly between the two transverse projections? | Yes. Each squared projection is half the input's squared norm. | [central_halves](LeanBornRuleDerivation/Apparatus.lean) |
| Do identical opposed arms select a single winner? | No in this preparation. Both arms respond and remain tied at every update. | [joint_detector](LeanBornRuleDerivation.lean) |
| Does retained memory break the tie? | In this symmetric preparation, two distinct responses coexist with equal positive central weights and zero strict wins on either side. | [equal_weights_no_wins](LeanBornRuleDerivation/Records.lean) |

**The step from weights to outcome probabilities remains open.** Equal weights in a single field do not tell us which arm records an event or how often that arm wins. No probability measure, noise, threshold, collapse or tie breaker enters the evolution.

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

[`Memory.equal_weights_no_wins`](LeanBornRuleDerivation/Records.lean) combines the equal input weights, both receiver contrasts and strict counts for the **same freely evolving history** at every sufficiently small nonzero step. Any sampling schedule gives zero strict wins on either side. All readings are tied, so the fraction among resolved trials is undefined. More generally, [`two_contacts`](LeanBornRuleDerivation/Contacts.lean) gives no exclusive records for any deterministic readout that reverses its labels under arm exchange in this symmetric lab.

The reverse update gives a useful restriction. Exact exchange symmetry of the full two-layer state at any finite time is equivalent to symmetry at the start. An initially asymmetric state can still give locally tied readings or lose its local imbalance to the environment. The theorem concerns the full infinite lattice.

### Supporting corollary for separate reset trials

[`no_universal_half`](LeanBornRuleDerivation/Trials.lean) applies Mathlib's infinite pigeonhole principle. Each trial starts afresh and the same readout can see only that trial's history.

Allow arbitrary fixed preparation maps from a phase to both initial layers and an arbitrary deterministic binary readout of the whole free history. Even an asymmetric reset detector is covered. Among infinitely many distinct phases of the form (n + i)/(n − i), at least one answer occurs infinitely often. Restricting to those phases gives an infinite sequence with a constant record. Its observed fraction stays at zero or one. This is a counterexample to a guarantee for every sequence. It makes no claim about typical sequences or the sequence generated by any particular physical source.

## Reproduce

With the pinned Lean toolchain and Python 3, run

```sh
python verify.py
```

The verifier builds the library, audits all local compiled declarations for axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and checks required dependencies. [C19Core](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481) and [Pauli](https://github.com/gpartin/LeanPauliDerivation/tree/4d6ca526f85882fa2899958dbd1c8ad18bd9f071) are pinned by commit. See [audit tool notices](THIRD_PARTY_NOTICES.md).

[Audit.lean](Audit.lean) also checks the eight statements from the [LeanPool submission](https://github.com/LeanPool/lean-pool/blob/fb60148da8353a094ea6c0f78b6ca5def49abaf7/LeanPool/C19Born/Submission.lean) against this repository's proofs. The source imports its pinned providers directly and builds independently of LeanPool.

## Open measurement problem

**Issue** — Single outcomes and their long-run relative frequencies remain underived.

**Why it matters** — A channel weight alone cannot establish a sequence of exclusive records.

**Symptoms** — The matched arms respond identically. A general fixed reset protocol permits a constant answer on distinct inputs.

**Expected symptoms** — A physical preparation would give one persistent record per trial and a derived count limit for repeated preparations.

**Root cause** — Exact exchange symmetry survives every free update. Separately, a binary partition alone places no restriction on which phases the source visits.

**Corrective action** — Use a physically motivated, independently prepared asymmetric detector state. Derive whether its imbalance changes sign or persists across contacts and whether it produces stable exclusive records. Bound the counts on that same trajectory without assigning a sign distribution. For the general Born rule the result would also have to track unequal weights.


## Reviewed LeanPool shared evolution

The unrestricted native two-field time step and its uniqueness proof now import C19Core.Extensions.InfiniteDynamics, using the reviewed consolidation from [LeanPool #1497](https://github.com/LeanPool/lean-pool/pull/1497). Existing physical claims and the original named readout interfaces remain unchanged.

## Research manuscript

Greg Partin (2026), **Exact C19 Spin Fractions from Phase Charge and Face Intensity, with Limits on Deterministic Detector Counts**.
[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) ·
[Paper citation and license](paper/README.md).
Published preprint: [DOI 10.5281/zenodo.25642139](https://doi.org/10.5281/zenodo.25642139).
The manuscript is licensed under CC BY-NC-ND 4.0; the existing code license is unchanged.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)

## Independent TauCeti target

The nonzero native prepared rest amplitudes define a projective ray. The component-to-total action charge on cube axis zero is compared with the independently defined TauCeti ray transition probability on the corresponding coordinate line for any nonzero input. The range, zero/one cases and a non-normalized unequal-input witness are explicit. This is a weight identity, not a physical measurement-frequency or exclusive-record theorem. The pinned library is [TauCeti 8da081f](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8). See [`TauCetiComparison.lean`](LeanBornRuleDerivation/TauCetiComparison.lean). The earlier Physlib comparison remains unchanged.

The ray comparison also covers an arbitrary nonzero native reference amplitude: the imported transition probability equals the half-angle polarization expression, the actual positive component-charge fraction equals that probability, and the negative fraction is its complement. An off-coordinate complex input and reference with distinct polarizations give 9/10 and 1/10. The physical record/count boundary remains unchanged.

## Independent Mathlib Hilbert operator comparison

For a nonzero reference amplitude, the native positive and negative filters are exactly Mathlib’s orthogonal projection on its complex span and on that subspace’s orthogonal complement. Both independent operators are symmetric idempotent projections, their sum is the identity, and their normalized squared norms are the native action charge fractions and the independent TauCeti ray probability and complement. This covers two-outcome mathematical projection weights, not arbitrary POVMs, a Physlib measurement event object or observed detector frequencies. See [`MathlibProjectionComparison.lean`](LeanBornRuleDerivation/MathlibProjectionComparison.lean).
