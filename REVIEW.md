# Review of the spin-weight derivation v0.4.1

**Claim suitable for review** — Exact spin-½ angular fractions from charge and a reconstruction using face intensities in V3.7. The Born probability interpretation remains a separate question.

## Checks from the headline down

| Challenge | Evidence and scope |
|---|---|
| Is the angular law a premise? | `Optics.combined` quantifies over unit analyzers, nonzero complex input and positive step size. It constructs the references before quantifying over the input. No angle-dependent gain or target weights enter the meter. |
| Could the normalization divide by zero? | `analyzer_exists` proves both reference powers and the blank signal power are strictly positive. `weights_from_action` and `Live.all_steps` establish positive denominators. Vanishing individual output channels are allowed. |
| Can we choose components to force the result? | `unique_axis` and `unique_split` settle uniqueness given the cubical Pauli operator and eigenvalue specification. The spin operator, analyzer axis and choice of phase charge as a readout are explicit inputs to the interpretation. |
| Are the fields genuinely live? | `gradient`, `next_step`, `unique_step`, `free` and `unique_run` tie both field updates to the incident action. In `Live.all_steps` each initial layer has spatially uniform Ψ and χ. The two constant χ triples may differ. Ψ uses the same nonzero polarization with a positive signed turn, for example 1 followed by −i at a positive step. `Live.closes` uses the vanishing χ Laplacian. `arbitrary_solution` covers every free history with those data. |
| Does the charge come from a discrete velocity? | `discrete_charge` uses the actual two-layer difference. `Live.preserves` uses a real multiplier and cancellation of its imaginary contribution. This argument also applies to other real multipliers. The half-angle law is not unique to the C19 dynamics. |
| Is a detector put in by hand? | The four coherent references, their phase offsets, the blank and the reconstruction are instrument choices. The response follows from the free equations. `response` uses the reverse neighbor and the face weight. `overlap_angle` supplies the geometric identity independently of the action. The apparatus is not spontaneously created. |
| Does one electron traverse all three settings? | No. The proofs compare the same polarization under three preparations. A uniform history has per-site charge, the periodic packet has total charge, and the face apparatus has a transient reading. No identification of absolute charges across them is used. |
| Do both responses and the tie occur together? | `Memory.equal_weights_no_wins` applies `Memory.two_contacts` to `stronger_labels` and uses `central_halves` at layer 1 of that very history. For sufficiently small nonzero steps, omitting one input changes a receiver coordinate at layer 2 and omitting the other changes it at layer 3. Every strict comparison ties at every sampling schedule. The two omission controls serve only to establish the responses. |
| What about separate trials? | The supporting corollary `no_universal_half` applies Mathlib's `Finite.exists_infinite_fiber` to one fixed Boolean readout of each reset history. It constructs an adversarial sequence of distinct phases. It says nothing about typical sequences, a source's sampling law or a readout with memory across resets. |

## Verification

Use `python -X utf8 verify.py` with the pinned providers. The audit checks every local declaration for axioms and checks dependencies of the headline theorems. It also applies the source proofs to the eight statements at [LeanPool #1497, fb60148](https://github.com/LeanPool/lean-pool/blob/fb60148da8353a094ea6c0f78b6ca5def49abaf7/LeanPool/C19Born/Submission.lean). This checks their types in the source environment. The port adapts Pauli helpers that this repository imports directly. See STAGES.md for units and preparation. The source has an MIT license. A local LeanPool port must separately pass the workspace precheck against a checkout containing Pauli.

## Outstanding event interpretation

**Issue** — No exclusive record law or long-run probability law follows from these weights.

**Why it matters** — An intensity fraction and a frequency of clicks are different observables.

**Symptoms** — The symmetric retained apparatus can receive two signals and record zero strict wins. Distinct reset phases can give a constant answer.

**Expected symptoms** — A count theorem would provide one record per trial and convergence to both angular fractions under a specified preparation protocol.

**Root cause** — The analyzer reconstructs two continuous quantities. The dynamics preserve exchange symmetry in the matched case and the reset hypotheses impose no sampling constraint.

**Corrective action** — If pursuing counts, specify an independently justified physical source and detector history, prove exclusivity and persistence, then derive empirical frequencies from that same history. Preserve the symmetry and reset counterexamples.


The LeanPool review retains the seven headline declarations; no_universal_half is preserved as a supporting result derived from the infinite pigeonhole principle, rather than presented as an eighth independent discovery. The entire native proof and its scope remain in the library.
