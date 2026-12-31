# Calls before a live scan

This supplies the dependency of 7.8.5.6.5. Use the installed executions
at `5f12e83796` with the paid visit comparison at `7861ba0a8`. The
claim is conditional on those segment witnesses at each reached call
site. The combined Lean proof must retain the witnesses identified
below. A failed sign implication such as CapActualCover alone cannot
supply them. An inserted read whose answer is discarded would preserve
that implication but could reveal the next scan answer.

## Invariant

For fixed secret, message and hash, at every reached scan n each query
already issued either belongs to an earlier scan at a counter below n,
is the seed, or has unpacked first word different from 3. Include every
occurrence, even a miss, a veto, an unused reply or a repeated call.
Use the actual list in TracePrefix at each cut. The empty list satisfies
the assertion. For concatenation, split list membership into the two
parts. For a change of stopping predicate, retain the same finite prefix
up to its endpoint and check that both predicates are false at the
earlier instructions. Equivalently read the list from the underlying
steps without a stop test. At each ordinary step it is unchanged and
at each issuing step append the actual packet. Never extend beyond a
local endpoint just by changing the predicate.

## Startup and HT

* Entry is quiet. At a live scan startup has returned with a pair.
  Use the actual CommonPrefix of SignLogA5Actual2752.beforeTip and the
  full search in SignLogA5SimClose2752.commonSim. The latter identifies
  the ordered calls even in recovery. Project the last conjunct of
  TopAgreement in SignLogA5FirstReturn2752 before passing to
  installedActualCover. For a direct prefix proof use the same
  scan_queries argument as topAgreement on the actual full search.
  Exit from the top call is quiet. SignLogIndexedBootSeed2752.seed_span
  and common_seed handle the seed. A terminal startup has no next scan.
* During a scan append its index query once. Decode, history tests,
  request setup, return routing and counter updates use the ordinary
  instruction paths. Skips have no paid segment. On a paid visit use
  the following argument for each HT layer reached, including layers
  which passed before a lower failure.
* In SignLogLowerReturnResult2752.lowerReturnsOfRecords specialize f
  to the actual hash. Name the third components of build.path and
  run.path B and S. The middle trace E is the empty trace from
  build.setupSeek. Compose B.trans (E.trans S) at the same lengths
  i, j, k as the displayed physical Prefix. Its list reduces to
  qs ++ rs. The existing allowJoin allow ok proves heapAllowed on
  exactly this list. Retain this additional conjunct in LowerReturns
  before eliminating the witnesses. The construction includes the
  fixed builder and every heap request. SignLogA5Triples2752.builders
  gives the permitted builder list. SignLogA5Tagged2752.taggedSearch
  records the physical trail using phaseAllowed at each step, including
  steps whose results do not survive. Neither a MatchReport nor the
  model-side finished projection of ProductAt suffices by itself.

## Owner

Strengthen the physical side of OwnerWalk and pairBudget from Prefix to
good with the same endpoints, lengths and leaf address. The following
are the local proof changes. All A5 filenames below have prefix SignLog
and suffix 2752.lean.

1. In A5Clear.clearTraced retain the last component of the **first**
   rowsTraced application. This is RowTrace on the installed side,
   including all ring calls. In A5Search retain the last component of
   the first seekHeaders application and append its empty trace, just
   as for the other side. Keep the resulting good in Front.left.
2. In A5OwnerWalk.ordinary use drySteps on the left as on the right.
   Silent dispatch, reloads, cursor updates and writes have empty
   traces. Compose physical good witnesses by goodTrans at every join
   and in pairBudget.prepend. Forget the extra field only where the
   consumer needs the underlying Prefix.
3. In A5LiveTip retain one from Append.run before projecting one.1.
   This carries the actual cache path including issued fills. In
   A5ChildPair retain the third component of the first childEntry.
   In A5MatchPair retain the fifth component of the first l.run.
   Each is the singleton trace with request s. Both files prove
   request t = request s and permission for request t. Rewrite that
   permission by the equality and use singleton membership for the
   left trace. This also covers a comparison followed by a veto.
4. In A5OfferStep keep the entire path from left.goodTotal, in all
   three branches, including the recursive prepend. This retains the
   callback packet on the very offer that causes a retry. At a retry
   append the empty trace in A5OwnerCuts.ownerCutKept, then the quiet
   loop return. Selection, final rejection and cap exits do not precede
   any subsequent live scan. No output suffix is required here.

Thus the strengthened local rules concatenate on the same finite path
as the cost proof. This is a source-level proof plan with the listed
local implications, pending validation of their joint application.
For both HT and owner, project the first conjunct of permitted at
every occurrence. Do the same for common at startup. The next counter
enlarges the earlier-scan range by one, closing the induction. Apply
message_tag, seed_ne and stream_injective as in SignerReplayPrice2752
to the resulting actual list before conditioning on its replies.
The stronger row-address separation for fresh search words still
requires the second conjunct and its own address comparison.
