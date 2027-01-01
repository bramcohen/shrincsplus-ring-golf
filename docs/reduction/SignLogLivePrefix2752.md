# Live scan prefixes on the installed signer

Paper argument at 10dc3c878d883a34ebcde80393f3a5c5712a52bf.
Addresses, counts and bounds below are measured by inspecting the
named Lean definitions at that revision. No timing estimates.

Use SignerLog.sub, top = Top.root scanFull sk. The keyed tree is the
actual top return state, not an arbitrary function of the view.
Specifically extend the key view by zero on unanswered cells, run
A5FirstReturn.topCall with this hash and take its state. For mark
evaluate top with the same hash and apply TopTokens.mark to the
returned pair (arbitrary fallback on none). Here and below a D-table
hash is extended by zero outside D.

## Entry, including top failure

Keep one additional conjunct in SignLogA5SignFull.sign_full's
SignResult, namely o = none implies x10 = 0. In the last
then_steps_var take the very same liveCall.finish witness. Split
o before dropping out.flag. At none that equality reads x10 = 0,
at some it reads x10 = 1. No converse to the current success
implication is being assumed.

Use beforeTip as in SignLogA5Actual.topAgreement. Apply commonSim
to this strengthened sign_full. Its safety premise is exactly the
scan_queries and calls_subset_footprint argument there, independent
of success. Concatenate the builder and pass prefixes. Retain their
lists, which are the leaves and fullPass lists respectively (use
builderCalls at the builder and restrictedTrace on the simulation
before weakening to common). Their concatenation is calls h top by
SignLogHT3HeapReturn.calls_root. In particular deterministic replay
with the zero-completed key view reproduces the return state. For
each hash step use agreement on the next list element, and for
ordinary steps use determinism. Outside D both extensions are zero.
The same replay on top gives its result. Equivalently, use the
exact Path of signer_seek.arrival followed by top_path on walk,
as in SignLogHT3HeapPath.returned_path before Exit.success. This
second route gives the exact list directly.

To identify the first return, use pricedReturn and dualTrace as
in TopAgreement.returned. The simulated prefix and priced prefix
agree up to the earlier return by determinism. The simulation runs
in the restricted image above the return site until the final
jump (the returnedPC exclusion of the A5 first-cut argument).
Thus the terminal flag applies to that first return. At none,
missExcludesBoot supplies the actual branch and jump followed by
the halt at 0x1374. No scan PC occurs before the return by the
either prefix, nor in those exit steps. There can be no live cut.

At some p use topAgreement.returned. Its proof chooses exactly
the priced return above. Keep that equality when constructing
Returned. In Returned.boot the trace through bothRun is the common
top list followed by the seed. In Returned.initialB keep the
boot_front equality saying startup has this same list and its
endpoint has ScanB at (0,0). startup stops at the first 0x1238.
Since Ready requires that PC, this endpoint is precisely cut zero.
common q includes unpackWord q.2 0 ≠ 3. This proves the entry
classification and supplies the actual top bank for the induction.

## Retain the left trace of paid work

Use the induction invariant ScanB = ScanAt together with TopBank.
Use the same Paid, launch and inputs as A5.selected. Here left
means installed and right means isolated. A model-only permitted
list would not suffice. The following describes the strengthened
induction on the proofs, before erasing their witnesses.

For each actual open segment of n steps retain the list of issued
hash inputs and the assertion that every member has first word
different from 3. Obtain the list from TracePrefix by setting the
continuation length to zero, paired with Prefix to exclude an
earlier stop. Forgetting the stop then gives the same n ordinary
or hash steps in execute, by induction on n. Lists concatenate,
Steps contributes the empty list, and good contributes its list
by projecting the first conjunct of permitted. This also allows
concatenation across different local stop predicates.

* Decode and the saved top walk in launch_with_decode are Steps.
  For each reached lower layer retain the two discarded trace
  witnesses in SignLogLowerReturnResult.lowerReturnsOfRecords.
  The actual build.path has list qs, setupSeek has empty list,
  and run.path has rs. These are the left paths at the physical
  entry s. allowJoin allow ok gives heapAllowed on qs ++ rs,
  exactly the required permitted clauses by SignLogA5Packets.
  Preserve this conjunct when passing to entryProduct. The report
  exit and handoff use the ordinary branches and the copy.trans
  call Steps of PathWindow.suffixCounted in SignLogA5Lower.
  This covers the final handoff into the owner too. On failure
  follow the report miss branch instead of entering another layer.
* For the ring front, in SignLogA5Clear.clearTraced keep the final
  component of the **first** rowsTraced invocation. Its type is
  RowTrace h p d s u, containing good on the left. Compose with
  the left seekHeaders ordinary suffix in A5Search.tracedSearch
  exactly as for the right. Retain that witness in Front.left.
* In OwnerWalk and pairBudgetFor strengthen the left Prefix to
  good at .leaf p. The base empty walk uses goodRefl. Ordinary
  moves use drySteps, and prepend uses goodTrans on the left as
  on the right. Weakening a budget leaves the trace unchanged.
  In the paired search induction (A5Induction.progress), keep the
  following local witnesses at the nonordinary moves.

  | Move | Left witness |
  |---|---|
  | Deep match | In Sound.matchPair keep the discarded trace of l.run. Its singleton is request s. The proof of allowed after rewriting by eq already proves permission for request s. |
  | Child match | In Context.childPair keep the first childEntry trace. The same rewrite uses the left frame header and tree. |
  | Menu fill or reuse | MenuPair.run returns good for both sides. Retain the first, including cold fills. ChainSplit.replay uses the actual prepared packet and Header, so no agreement of cache contents is needed to infer its tag. |
  | Owner offer | In OfferAgreement.step keep path from left.goodTotal, instead of projecting path.1 in the cut, selected and resume branches. The resume branch composes with the smaller induction result. |
  | Exit | ownerCutKept has empty trace on retry. A5Packed.packed gives the dry packing path on success. |

  Thus the strengthened pairBudgetFor follows by the same decreasing
  budget induction, with the same endpoints. This is a proof by
  retaining intermediate evidence, not an implication from the
  erased pairBudgetFor statement. In particular the two sides
  need not have equal lengths.
* In launchVisitFrom split on the successive pass flags as in
  the original proof. Concatenate only reached stages. On a
  retry the log write, resume helper, register restore and guard
  are ordinary steps (A5Retry, BankSteps.failure_exact and
  SignLogCapResume). Retain the ending ScanB when active. At an
  exhausted guard the exit is reject. Successful packing ends
  in the output halt. Neither halt ECALL is a hash request.

## Identify the cuts without a PC invariant on every helper

At index k, SignLogCapScan.call gives 12 straight-line preparation
steps from 0x1238 to the hash ECALL at 0x1268 with packet Q(k).
The intervening PCs increase by four. ScanAt.tail is Steps after
that reply. The direct and marked cases use BankSteps.direct_exact
and marked_exact to keep the bank. The paying case uses the left
trace just proved. Therefore each complete iteration has exactly
one first-word-3 call, Q(k), at its initial scan, followed by
none through the next ready state or termination.

Suppose an earlier candidate for the next ready state occurs
strictly inside this iteration. It cannot occur in the initial
preparation or at its ECALL by the PC values. At the proposed
candidate apply call again. If the remaining distance to the
constructed endpoint is at most 12, the endpoint would be at
one of the preparation PCs strictly after 0x1238 or at 0x1268.
It cannot be the next ready PC or a halt. Otherwise the new hash
step would occur inside the word-3-free suffix, impossible. The
argument compares finite paths before truncating to execution
fuel. In particular, if the constructed next ready time exceeds
the fuel, no earlier in-fuel candidate can appear. No assumption
about what a missing cut records is used.

Induct from the entry endpoint. The next actual ready has the
index and payment count allowed by Cuts.cutAt, and the preceding
argument makes it the least such time. A terminal path precludes
a successor. Each live interval therefore has precisely the
classification required by SignLogScanUnread2752. Concatenate by
beforeScanList_induction and use scan_not_before at the live
index bound. This supplies the live-table premise of cut_hinv.

The trace strengthenings above, including the left witnesses and
keyed return identification, are paper steps to implement in Lean.
The argument is specific to this signer and these keyed views.
