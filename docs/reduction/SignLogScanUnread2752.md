# CERT.3.2.7 — the domain of the unread claim

Source measured by reading the definitions and call sites at
`dda7b557aee6fb0736d989c0be610767a84ebdf3`. The numerical bounds
below are exact consequences of those definitions. No run was timed.

## Obstruction in the proposed interface

Fix all the parameters of SignLogCapMomentCutClass2752 including a
table g. Write Q(k) for scanQuery and L for CYCLE_LIMIT. Then

    (∀ i : ℕ, Q(i) ∉ calls through cutT i)
      ↔ (∀ k : ℕ, Q(k) ∉ calls through L).

For the forward implication instantiate i = k + 2^64.
SaltWire.index uses BitVec.ofNat 64, so Q(i) = Q(k) by reduction
modulo 2^64. If cutsG i were some (n,j), Cuts.cutAt_spec and
Ready.active would give i + 2^21 * j < 2^25, impossible. Thus
Cuts.timeL returns L. The reverse follows from cutT_le and inclusion
of prefix calls in full calls (each issued call in the shorter
execution occurs at the same step of the longer one, by determinism,
including when execution has already stopped).

In particular **any** table issuing the first scan query within fuel
is a counterexample at i = 2^64. The signer-side witness condition
can be stated locally. Reach an open ScanAt for index zero with
enough remaining steps to execute the call including its hash step.
SignLogCapScan2752.call identifies its packet with Q(0). Concatenating
that prefix and the call puts Q(0) in the full calls. Reaching the
ready PC alone does not guarantee sufficient fuel. Existence of such
a table for the installed image is a gap here. This is an exact
incompatibility with any run doing a scan, not a measured execution
or an unconditional witness for that image.

## Restrict the premise at its uses

Keep kap, cutT, q0C and the fiber lemmas unchanged. In the stage
and replay arguments replace the invariance premise at fixed i,j by

    ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) →
      ∀ h a, τ h = c ↔ τ (Function.update h (q₀ c) a) = c.

In SignLogCapMomentStageLaws2752 the calls to fiber_skip_le and
fiber_fresh_le (source lines 262 and 399) occur inside the positive
hne branch. Use hinv c ⟨h₀,hc₀,hl₀⟩ after destructuring hne in the
skip proof and hinv c hne in the fresh proof. In
SignLogCapMomentReplay2752 line 271 use the very witness
⟨h₀,hc₀,hl₀⟩ passed to hshared_s. The negative branches use no
invariance. Propagate this extra binder through the wrappers.

At cut_hinv assume hunread only for g with liveAt i g = some j.
For the forward direction transport the witness to g by liveAt_class
using equal kap. Apply q0C_eq and kap_update as before. For the
reverse direction transport it instead to the **updated** table
g' whose kap is assumed equal to c. Thus q0C c = sq i g' and
hunread applies at g'. Restore g q at this same coordinate with
kap_update on g'. The double update returns g and proves the reverse.
No unread fact at a dead table enters this argument. Keep hkey as in
the original proof. Merely bounding i would still leave missing cuts.

## Run lemma needed after this change

Here is a sufficient local specification separating the remaining
image proof from the list and cut arguments. Keep entry and the seed
reply fixed throughout the run. For open cuts use half-open intervals
of step numbers, assigning each call to its issuing step.

* **Entry gap.** For cut zero at n, every call before n is the seed
  or has unpackWord q.2 0 different from 3.
* **Transition gap.** Between consecutive cuts k at n and k+1 at m,
  every call in [n,m) is the seed, has that word different from 3,
  or equals Q(k). This includes intervening payment work. The scan
  call lemma identifies the designated packet but does not classify
  all intervening calls.

Induct on i with cutsG i = some (m,j). At zero the entry clause
gives BeforeScanList directly. At a successor unfold Cuts.cutAt.
The none predecessor is impossible and the some predecessor gives
a strictly earlier n. Split the issued list there by determinism
of execute. For any old stream witness l < k retain l < k+1.
For a new scan use k < k+1. The seed and word alternatives persist.
Hence every call before m satisfies BeforeScan at i. A live witness
gives the cut by Cuts.status_some and the index bound by Ready.active.
Now cutT = m and scan_not_before excludes Q(i). This proves the
restricted claim conditional on the two image gaps. It requires no
classification of a suffix after the last cut.
