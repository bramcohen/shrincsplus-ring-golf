# Installed scan gaps by induction on the actual cuts

Use the canonical `topTree`, `treeK` and `markK`. Carry
`BankFrom (treeK sk x)` at the precise state of every successful cut
lookup, in the execution at a single sample `x = (m,g)`.
No bank proposition is needed for a missing cut.

## One physical transition

At a known cut `(k,n,j)`, readiness supplies a `ScanAt` and its
failure history. Adding the carried bank gives `ScanKept`.
For fixed returned roots `p`, `markK_eq` and the root selection
identify the mark with `Signer.TopTokens.mark p`.
The theorem `dispatch_kept_exact` gives the ordinary post-answer
run to either the skip cut or the exact paying state. Before this
run, `LogCap.call` supplies the twelve ordinary instructions and
the singleton physical query `q_k`. Both routes therefore start
with the same exact query.

On a skip, keep the witnessed `Cut` at count `j`. On a payment,
use the existing `Returned`, `OwnerStartup` and `Started` inputs
and the exact `Paying` fields to form `Paid` at the dispatch
endpoint. Append `paidReturnTrace` with the original bank. It ends
at a witnessed cut with count `j+1` or a physical halt. All appended
queries have first word different from three. In either case the
classified list is the singleton `q_k` followed by a list of such
queries, and the elapsed instruction count is positive.

Prepend the open execution of length `n` via the false-stop
transport and replay the concatenated trace at its elapsed fuel
`T`. This gives the exact state and exact call list. A ready
endpoint gives the corresponding `Ready` and its bank at `T`.
A rejection entry has a compression plateau by
`runBlocks_eq_at_reject`. A halt ECALL has the same plateau:
`Issued.Halt` gives its fetch and mode, hence the remaining
fixed segment is closed with zero query blocks. Split after the
open prefix exactly as in `runBlocks_eq_at_reject`, and use the
zero-block bound on the suffix. Either terminal branch gives the
stable endpoint in FirstPaidCut2752.

## Transfer the bank and prove the gap

Given a successful lookup at any index, `Cuts.cutAt_le` supplies
cut zero. Apply `installed_boot_bank` there to fix the roots,
return, startup witnesses and base bank. Induct on the index of a
successful lookup. The actual predecessor given by
`Cuts.cutAt_pred` has the bank by the induction hypothesis.
Apply the one-transition proof to the predecessor. A terminal
plateau rules out the given next cut. For a ready endpoint
`T < CYCLE_LIMIT`, `next_cut_eq_of_classified_ready` identifies
the next-cut time and payment count with the witnessed endpoint,
and transfers its bank. For `T ≥ CYCLE_LIMIT`, the supposed next
cut occurs strictly before `T`. Extend the classified list by
the endpoint's twelve quiet instructions and use
`no_ready_in_classified_suffix` on that supposed cut. This also
rules out the latter case. The induction applies to the same
sample and the same canonical tree at every step.

To get `StepGap`, fix an index and a successful lookup. Use the
bank induction and the fixed startup witnesses from cut zero.
The one-transition proof now supplies the exact list and an
endpoint for `stepAt_of_classified_endpoint`. If a lookup fails
there is no instance of that transition obligation. For the
entry gap, a successful cut-zero lookup gives a live sample by
`status_of_ready`, so `entryGap_installed` applies; otherwise
the implication has no input. These gaps yield the existing
live unreadness statement. A class represented by the current
live table is inhabited by that table itself, with its class
equality reflexive. This supplies the live class witness.
