# A local potential for the complete paired owner search

Use the following replacement for global event counting. Work on
the left state. Let C_i = (LIMIT_i − START_i)/32 and let

    F(i,z) = 3400 z                       for i < 4
             700 z + 6 z²                 otherwise.

The free balance at i is F(i,C_i) − F(i,c_i). Sum over
1 ≤ i < 2N. The first entry is zero. A successful commit costs
the difference at just one index. It releases 3400 at a root
child and 706 + 12 c_i deeper. Bounds.capacity implies c_i ≤ C_i
and strict inequality when room is present. START and LIMIT
are invariant, including across a callback. Free balances are
unchanged by cursor moves. A failed attempt with room can use
the same amount since it requires no continuation.

Sum a second balance over 2 ≤ i < N. Zero cursor contributes
zero. Otherwise read n = STEP and k = (CUR − A(peer i n))/32.
Charge

    S(n,k) = 50 + 4 (count n − k).

Paused.restore and Layout.address identify the cursor even
when k = count n. For the natural subtraction use the bound
on START + 32 k by END, and positivity from START. The
expression uses no child counts, so the only dword that can
change this sum at a scan or commit is the active frame's
packed word. At a fresh nonroot supply the parent cursor
remains zero. Add S(n,0) explicitly for this one scan.

Also reserve D(i) = 18 times the number of thresholds among
2,4,8,16,32,64 strictly above i. Passing to either child
costs at most 18 and reduces D by 18 for every internal i.
Use the sum of both balances, D(current), Cache.credit L,
84845, and 40 slots on the left as the common budget. Add
the respective callback credit on each side. For the
induction one may leave out 40 slots, since ordinary moves
preserve slots and IndexedPair.bucket handles every callback.
Induct on this common part over seek and fresh nonroot supply
simultaneously. In the fresh case D uses the parent.

* Full costs 4+1+7. Descent preserves both balances.
* Empty scan costs at most 33 + 4(count n − k), counting
  the seek prefix for suspended or word 18 entry for fresh.
  The next seek uses the same D and no suffix balance here.
* Hit costs at most 37+4r. The new suffix begins at k+r+1
  and the old balance drops by 4(r+1) including the fresh
  case. Indexed success costs a further 2613 and at most
  33 for the root loop outside callbacks, returning to a
  root seek with D ≤ 108. Rejection costs at most 2617.
  Thus 3400 suffices. The continuation premise B ≥ 4
  follows from the permanently reserved 84845.
* For deep hit add 55+7c_i, or for a tip allow 6+264+7c_i
  plus the cache credit drop. The waiting parent had chosen
  i as source, so its opposite length is at most c_i+1.
  Its new S(n,0) costs at most 54+4c_i. Even allowing all
  108 for the new D, both costs fit 706+12c_i and leave a
  strict decrease. A tip has no internal suffix of its own.

For initialization sum F(i,C_i) by rows of Nodes, starting
at width 1 and doubling. The first two rows use the linear
rate throughout. The remaining rows start at width at least
4. The three amounts for heights four, five and six are
383289376, 364848416 and 373708256. At the root all cursors
are zero. Adding 108, 267 times 4480, 84845 and 40 times
1150000 gives at most 430570489. Adding 158869778 leaves
76871154 spare within 666311421. This argument requires no
a priori bound on total visits, suffix lengths or retries.
