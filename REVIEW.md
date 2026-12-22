# Review of the spin-weight derivation v0.4.0

**Claim suitable for review** — Exact spin-½ angular fractions from charge and a reconstruction using face intensities in V3.7. The Born probability interpretation remains a separate question.

## Checks from the headline down

| Challenge | Evidence and scope |
|---|---|
| Is the angular law a premise? | `Optics.combined` quantifies over unit analyzers, nonzero complex input and positive step size. It constructs the references before quantifying over the input. No angle-dependent gain or target weights enter the meter. |
| Could the normalization divide by zero? | `analyzer_exists` proves both reference powers and the blank signal power are strictly positive. `weights_from_action` and `Live.all_steps` establish positive denominators. Vanishing individual output channels are allowed. |
| Can we choose components to force the result? | `unique_axis` and `unique_split` settle uniqueness given the cubical Pauli operator and eigenvalue specification. The spin operator, analyzer axis and choice of phase charge as a readout are explicit inputs to the interpretation. |
| Are the fields genuinely live? | `gradient`, `next_step`, `unique_step`, `free` and `unique_run` tie both field updates to the incident action. `arbitrary_solution` quantifies over every such history with the specified uniform initial data. Spatial differences vanish in this class. A positive signed turn is necessary for the stated positive-charge interpretation. The example 1 followed by −i witnesses it. |
| Does the charge come from a discrete velocity? | `discrete_charge` uses the actual two-layer difference. `Live.preserves` uses a real multiplier and cancellation of its imaginary contribution. This argument also applies to other real multipliers. The half-angle law is not unique to the C19 dynamics. |
| Is a detector put in by hand? | The four coherent references, their phase offsets, the blank and the reconstruction are instrument choices. The response follows from the free equations. `response` uses the reverse neighbor and the face weight. `overlap_angle` supplies the geometric identity independently of the action. The apparatus is not spontaneously created. |
| Does one electron traverse all three settings? | No. The proofs compare the same polarization under three preparations. A uniform history has per-site charge, the periodic packet has total charge, and the face apparatus has a transient reading. No identification of absolute charges across them is used. |
| Could exact weights be mistaken for event counts? | `joint_detector`, `Memory.two_contacts`, `Memory.diagnostic` and `no_universal_half` preserve the limitations. The symmetry argument applies to label-respecting readouts in the matched lab. The reset counterexample uses an adversarial stream of distinct phases. Neither excludes all asymmetric instruments or source processes. |

## Verification

Use `python -X utf8 verify.py` with the pinned providers. The audit checks every local declaration for axioms and checks dependencies of the headline theorems. See STAGES.md for units and preparation. The source has an MIT license. A local LeanPool port must separately pass the workspace precheck against a checkout containing Pauli.

## Outstanding event interpretation

**Issue** — No exclusive record law or long-run probability law follows from these weights.

**Why it matters** — An intensity fraction and a frequency of clicks are different observables.

**Symptoms** — The symmetric retained apparatus can receive two signals and record zero strict wins. Distinct reset phases can give a constant answer.

**Expected symptoms** — A count theorem would provide one record per trial and convergence to both angular fractions under a specified preparation protocol.

**Root cause** — The analyzer reconstructs two continuous quantities. The dynamics preserve exchange symmetry in the matched case and the reset hypotheses impose no sampling constraint.

**Corrective action** — If pursuing counts, specify an independently justified physical source and detector history, prove exclusivity and persistence, then derive empirical frequencies from that same history. Preserve the symmetry and reset counterexamples.
