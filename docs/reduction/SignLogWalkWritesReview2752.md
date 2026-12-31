# HT3 write path review

I checked `SignLogWalkWrites2752.md` at `4d783185de` against
`bramcohen/opus-g1-ht3walk` at `baccc8669` and
`SignLogTraversalBanks2752` at `7486f90443`. The proposed statements,
event accounting, two length bounds and totals check out on paper.
This review does not establish a combined Lean build.

## Interface and integration

The binders match SignLogHT3WalkBudget2752.walk_from. Its post is
WalkEnd at the actual endpoint, so strengthening it by conjunction
does not change the early return witness or the Five existential.
At `9421bf3cf`, SignLogHT3WalkFirst2752 supplies the signer instance
with b = 0x5a3c, rb = 0x5808 and ra = 0x1010. Launch.First unfolds to
Loaded at the same r, as required by WalkWrites.fromSeek. The other
handoff in that snapshot proves a bound to done. It does not supply
the intermediate state and history needed by this consumer.

Keep the **bank version** of SignLogHT3WalkStore2752 when integrating
these snapshots. SignLogInsertBanks2752.Pool.store calls store_mem_at,
absent at baccc8669. The bank version preserves the original store_mem
signature and Store relation. The batch pass also has a distinct
store_mem' in SignLogHT3JoinHeap2752. The proof needs the traversal
and HT3FinalRoot2752 declarations in scope alongside the walk.

## Event check

Induct with a fixed initial state a, even as the reference heap q
changes. The inductive claim is that every path from a to the current
state extends to the endpoint chosen by the local execution proof.
For continuation proofs pass the resulting path to the continuation.
Starting at a = r uses WalkWrites.start. A closed segment alone
cannot be inverted to recover an endpoint.

* Both Heap.start and HeapUpTo.start identify the current list base
  with q's. Substitute backwards in finish to get the equality at the
  current state required by put. At a frontier use the extra reflexive
  inequality in HeapUpTo.finish. Strict room comes from the nonfull
  branch and the heap bound. A tip Store includes its read prelude.
* For either match insert, write the cursor first. The Store starts at
  the post-write state t with the same count. Apply put there using
  ptrT and the updated heap. Advances have only the preceding read
  and the cursor write. The latter permits j = 1.
* At the loc 43 exit the path already covers the dispatch and scan.
  Extend through the root write and setPC, then Returned.mem on
  selection or setPC and the restart transfer on restart. Full
  transfer likewise supplies unchanged memory. No step needs to
  identify the earlier invariant state with the transfer input.
* For completed tips extend through the seek read before using tip.
  Each batch has its own input and output witnesses from JAt.input
  and FixedBatch.batch. The layout field equals node f by frame_nat.
  This supplies batch directly, including the last one. The short
  constructor is unnecessary.

The scan endpoint t supports fromSeek. The copied and saved theorems
additionally need StartupBanks r and their actual copy or acceptance
and save witnesses starting from t. Early return gives the path to
the returned state by memory equality. If the path to the earlier
offer v is wanted too, retain it before applying Returned.mem.

## Last batch

Five is at loc 159. Combine 5, run frame 4 and frame 3, then lazy 2.
Only the first three calls require the decrement premise. At 2 the
input parent is frame 1, or 0x92040. Repeat the bounds inside combine
through the batch, omitting after. For Last.Context, use x6 and the
layout equalities, and transport the saved link via regs at x3,
heap.outside at free and link. The left pointer is the low word at
frame 1 plus 16, static under HeapUpTo.static with shape, hence
frame 2 by shape.left. The right output and used addresses are
frame 3 plus 48 and 52.

Let A be listStart q 3, C = cap 3 and d = A + 64 C. Use a single
output witness from mem.done at 3 for the length n, used pointer,
output and slots. Then n ≤ C and d + 4 n ≤ A + 68 C ≤ 2^24 by top.
The base is 8-aligned. Each slot reads A + 32 i with i < 2 C, so
it is 8-aligned and ends at most at A + 64 C. The left output ends
by listStart q 2 + 68 cap 2 ≤ A ≤ d by apart. This proves the
ListData and separation requirements. Last.ready gives exactly the
scan state. Its left length is bounded by survivors_le, bt.size and
g.cap = cap 2. Its right length is n. Both caps equal 7183.

## Independent price check

For C = cap f and K = cap (2f), sum the record charges 7i + 435
for i below C and the step charges 4(floor(i/2)+1) + 40 + 220
for i from 0 through 2K. This bounds jPot by joinCost_le for
st f below stepCap. At equality curOk forces cursor zero and the
join term vanishes. Add 25 for lazy. For combine use
21 + 8(K+1)K + (7C+16)C + (14C+47)C + 17C.
The lazy block bound follows from the count increase, the batch
bound from bt.blocks and the capacity bound. Frame 5 has paid lazy.

| Frame | C | K | Blocks | Lazy | Combine |
| --- | ---: | ---: | ---: | ---: | ---: |
| 5 | 1492 | 543 | 1492 | 0 | 49229861 |
| 4 | 1492 | 543 | 2984 | 9901411 | 49229861 |
| 3 | 7183 | 1492 | 14366 | 193375997 | 1101900378 |
| 2 | 7183 | 1492 | 14366 | 193375997 | 1101900378 |

The suffix adds 33208 blocks and 2698913883 ordinary cycles to
99730 and 975912094. The totals are **132938 and 3674825977**.
The early branch uses next and weakening. Against the walk budget
of 228327 and 4318522852 this leaves 95389 blocks and 643696875
ordinary cycles. Pricing the subsequent scan and continuation
remains separate.
