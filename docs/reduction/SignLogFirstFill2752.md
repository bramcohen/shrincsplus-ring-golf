# F — first fill on the failure-log image

Use the success premise and conclusion of
[SignCallFloor §1](Uniform2754WorkerThreeSignCallFloor2752.md) with
SignerLog.sub throughout. No public key hypothesis is needed. The
key comparison in S11 may be dropped for this purpose. Work with
the signing startup's own top return and tokens, even when given
an arbitrary fixed h. Stop at the first completed fixed ring.
This gives a proof independent of the owner's success.

## 1. Use the physical scan

For [SignerLog.image](../../src/SignLogImage2752.lean) use the
initial counters of [LocalPaths'](../../src/SignLogPaid2752.lean),
2^25 and 26. For the separate capped image of
[CapIssuance](SignLogCapIssuance2752.md) instead use F=2^25, 15
and the moving limit L(j)=F−j·2^21. These are different entry
hypotheses. A proof using a forced stop at 15 does not work on
the former image. The following induction works for either set
of physical cuts. Use the loaded memory and code for the chosen
image at every transition.

Carry an actual interpreter prefix at fixed h from the submitted
initial state. For a finite nonterminal segment record its endpoints,
executed steps and lower bound on the number of hash **requests**.
At a hash step append one and use the actual answer. At an ordinary
step append zero. Concatenation adds the counts by induction on
the first trace. On a successful execution split at any such prefix.
If fuel or cycles were exhausted before the specified cut the
deterministic execution would have failed. Otherwise each step
agrees by equality of the fetched instruction, state and h, leaving
the successful suffix. A reject terminal contradicts success.
This is the strengthened version of a cost-only Piece required here.
Never concatenate the logical startup bind of each stage.

At startup keep the leaf endpoint before ports and the 380723 raw
requests of [HT3LeafSeek](SignLogHT3LeafSeek2752.md) and SignCallFloor
§3. The coefficient and chain intervals contribute 447 and 380276.
In that interval each counted call is a one-block request. Keep the
subsequent heap walk and boot to 0x1238 with zero credit. The
alternative top miss rejects. Start with the ordered root tokens
and quotient words, empty history, initialized log and bitmaps,
loaded message, seed and nonce counter. Preserve the tape entries
on processed indices only.

## 2. Strong induction at the live scan

At 0x1238 suppose the fixed prefix has reached index i after j
paid failures, the log and bitmap represent those failures, the
saved top and hot tables are framed, and the suffix succeeds.
Prove that before this suffix ends there are three successive
selected lower builds from one payment followed by the fixed ring.
Induct on 2^25−i. An exhausted counter rejects. On the capped
variant require i<L(j) and j<15 as well.

Read the digest at the current salt. The check of the history,
bitmap and route has two continuing outcomes. On a skip keep the
actual SkipRun, updating the tape only at i. A closed exit is
impossible. Otherwise i increases by one and j is unchanged, so
apply induction. On payment use the paid decoder and saved top
walk to the HT2 entry. Retain packed place p, saved index i+1,
the actual target and the log frame. In the next table the miss
column gives the **physical** handler, including the new branch
log on the last row.

| Layer | Entry | Caller | Miss | Tree index | Leaf requests |
|---|---|---|---|---|---:|
| HT2 | 4d18 | 1c88 | 142c | p shifted right 28 | 570411 |
| HT1 | 41ec | 1e10 | 143c | p shifted right 19 | 917683 |
| HT0 | 3748 | 1f74 | 8cd8 | p shifted right 9 | 570411 |

At each entry save the actual leaf interval before weakening to
a budget. Its group counts are 43,83,43. A group contributes one
request, each leaf one PRF request and its chain steps. Thus the
two 512-leaf counts are 43+512(1+21·53), and the 992-leaf count
is 83+992(1+22·42). Use the same returned triples to initialize
the heap. Preserve the trace at each of the following cuts.

* At the first descent and every resumed descent keep the stable
  heap, next unexplored pair cursors, stored entries, twin flags,
  stack of pending child requests, remaining root slots and the
  caller's saved words as in [AtRequestTraversal](SignLogAtRequestTraversal2752.md)
  §§Stable heap through Search. A cached request reuses its value.
  A fresh descent pushes the waiting parent. On return advance
  precisely the waiting cursor and update its entry and twin flags.
  Exhaustion unwinds to the caller or a waiting parent. Retain
  the chosen successor of each instruction rather than inferring
  a path from its cost bound.
* At an offered root retain the heap after the offer. A decline
  consumes the slot and resumes with this heap and the same stack
  restoration, never a new leaf interval. A local refusal follows
  [SignLogRefusal](../../src/SignLogRefusal2752.lean) at the changed
  status branch. A rejected exit is impossible. For a resumed
  search the remaining execution fuel strictly decreases, so
  nested induction on fuel suffices without a first-match estimate.
* On zero use Row.failure. HT2 and HT1 write their bitmap entries
  and preserve the log by [RefusalRetry](../../src/SignLogRefusalRetry2752.lean).
  HT0 jumps at 0x1f84 to 0x8cd8 and uses
  [inv_branch](../../src/SignLogAppend2752.lean) before 0x1450.
  Use the corresponding history invariant, with log projection
  for logged stages only. Closed slots or an exhausted retry reject.
  On continuation the restored live state has i+1,j+1 and the
  new failure prepended. For the capped variant check i+1<L(j+1)
  after updating the paid count. Discard all provisional lower
  credits and apply the outer induction. The 0x8ce8 owner handler
  is beyond the desired cut.
* On selection keep the two pointers from this return. The ordered
  handoff stores the path and next target at B+32 with divisors
  55713,55563,54398 in table order. Follow the actual successor
  to the next row or to 0x69cc. This uses the reached ring state,
  with the saved salt and frame. An arbitrary state satisfying just
  the Ring projection would lose those data.

In the all-selected case take the fixed ring to first owner seek.
The price at 44 rows for heights 4,5,6 is respectively 780143,
793974,807293 by SignCallFloor §5, excluding the additional 49.
This completes the induction. The three credited leaf intervals
are disjoint from one another, the ring and startup.

## 3. Accounting and port boundary

Summing gives 3219371 ≥ 3217187 requests. Map through run_calls
and calls_map. On the retained destination all-message success
therefore pays 3217187 on every occurrence. Follow count_steps
with weights zero on done, one plus the continuation on an ask
and 3217187 plus the continuation at the actual result on an
issue. Repeated calls count again. With key cost 380724, a player
asks, v verifier reads and r issues the padded suffix length is
at most Q−380724−102178r < Q−6. This keeps the reader's 3115008
padding and costs no additional µG.

For Lean the local reached-cut witnesses above remain actual image
obligations. In particular port unchanged leaf and ring instruction
slices by equality of fetch at the **source PC** and equal payload
reads. Use explicit changed-word steps at the refusal, log and
retry sites. SignerLog.image.changed is documentation, not a proof
of slice equality. Neither LocalPaths'.bound nor a capped-image
path theorem alone supplies a lower bound for SignerLog.sub.
