# Pricing the HT3 walk through both exits at 2,752

This extends HT3FirstPassWalk2752 (6b22d750d). Use the instruction
windows of the layer 3 signer, base 0x5808. Use the heap correspondence
in SignLogHT3HeapReturn2752 (21d8cdb70) or the simulation in
SignLogHT3BatchDescent2752 (dceb2574f4) for data. The argument here
gives the return semantics and a single price from the first seek
through either return. It also prices a failed search. All comparisons
are deterministic for the same reply function as the caller.

## The exit at 0x1010

Fix E = tailEntry sk m and a successful abstract evaluation some p.
At the successful offer require CallerFrame E, x2 = 0x18d0, the
control pointer x3 and saved link 0x1010, Lists, Records and
InList for x17 in frame 2 and x18 in frame 3. Require that the
two slot values equal p in left-right order. Obtain these premises
as follows.

* A first-pass root match has mode zero. Take the representations and
  indices **at the return of fill_run**, before forgetting the winning
  half in decide1. The hit indices are strictly in range. The odd
  draw exchanges the source registers to keep x17 on the left.
  pick_val identifies the slot values. If x26 is nonzero this match
  transfers to batch and none of its pointers may be used as a final
  selection. Otherwise branch from matched to offer and fall through
  both tests to selected.
* At the second root entry x4 = x6, x7 becomes two, and the two
  completed children have ordered output lists. Test their Cartesian
  product left first, then right within a row. At the start of row a,
  all earlier rows failed. At column c all earlier columns of a failed.
  The two loaded pointers are precisely the slot pointers indexed by
  the corresponding usable indices. Labels are residues for the parent.
  A match is therefore the head of pairsB at 1. Apply pickH_val and
  the equation for rootPick to identify p. The first offer test jumps
  to selected regardless of x26. In particular a duplicate elsewhere
  cannot veto this result. If the rows end without a match, rootPick
  is none and filter at frame 1 branches to miss.

At selected the two loads at each pointer put the low and high limbs
in x12,x13 and x15,x16. The signer sets x10 to one and loads the link
into x1. The indirect jump clears bit zero of 0x1010, giving 0x1010.
There are eight instructions from selected, at most two more from
offer. TopCall.Code.accept applies in either case. The memory, x2,
x17 and x18 are unchanged. In particular the definition of chosenPair,
which reloads from the pointers, gives the same result as decoded
on the four returned registers. Every represented value is below
131·2^120 < 2^128. Apply TopTokens.child_eq to each limb pair to
obtain chosenPair t = p in width 129. A miss has zero flag, cleared
limbs and the same return PC. Its TopBack.hit implication is vacuous.

Here are the four fields of Signer.Scan.Chosen E (mark p) t.

1. The stack follows by register preservation.
2. Transport Lists and Records by memory equality, and both InList
   proofs by the two register equalities. For 2 ≤ i < 824 prove
   InList at SaveTop.source t i by strong induction. The two base
   cases use x17 and x18. For i ≥ 4 take j = i/2 and b = i%2.
   Then 2 ≤ j < 412 and j < i. Apply Records at the induction
   pointer and b. The relation 2j+b=i identifies the required frame.
   The record link is the selected half of the word at offset 16
   exactly as in source. InList.source uses the aligned start, the
   lower bound 0x80000 and the room for 32 bytes up to END to give
   SaveTop.Source. This is HT3Walk.readable, independent of uniqueness.
3. Apply congruence of mark to the chosenPair equation.
4. Every StartupWord is a caller address. The finite list lies below
   0x2000, both bitmap intervals lie in [0x2060,0x80000), and the
   high tail starts at 0xff6000. The extra interval [0x10000,0x40000)
   is also in the middle caller interval. Apply CallerFrame pointwise.

The same middle interval covers LOG and the boot span
[0x70010,0x710e0). The loader zero at LOG is preserved, and 16 and
24 are below 0x2000. Thus one can use tree = t and mark = mark p
in TopBack, with reflexivity in the hit implication. This proof also
works at a direct offer without a Root.Accepted witness from a batch.
For an existential TopBack without the abstract equation take the
mark of chosenPair t. For a failed return use any mark.

## A common account for both passes

For j from 2 through 823 put Cⱼ = capacity j. For each join 1..411
put Dⱼ = capacity (2j) = capacity (2j+1), including the root.
Use four sums

    C = Σ Cⱼ = 59570,         Q = Σ Cⱼ² = 119499898,
    D = Σ Dⱼ = 29785,         R = Σ Dⱼ² = 59749949.

The equalities 2D = C and 2R = Q follow by sibling pairing. Compute
C and Q with the following constant intervals, using upper endpoints
excluded. The internal breakpoint at 103 changes the child capacity,
but leaves the capacity of the frame itself unchanged.

    start     end      Cⱼ
        2       4    7183
        4       8    1492
        8      16     543
       16      32     263
       32      64     180
       64     128     144
      128     206     140
      206     256      14
      256     412      13
      412     824       5

Keep the following counters across the first-pass exit. The lazy list
is extended in place. Neither the first-pass twin exit nor a full
descendant resets any of its ancestors.

* I counts all insertions over all modes. At j the insertion indices
  form an initial interval starting at zero. The complete length is at
  most Cⱼ and the subsequent extension at most Cⱼ, so I ≤ 2C. There
  is one one-block hash per insertion and no other hash after setup.
* U counts nonroot use operations, including hits of old_pair. USED
  starts at OUT and each use advances by four up to STOP. Thus U ≤ C.
  Tip output writes and filtering are counted separately below.
* A counts distinct lazy draws started, including the last one if
  suspended. At j, STEP starts at zero. A new draw starts only after
  advance, apart from the first. In mode zero a successful draw needs
  that slot of the child. A failed demand ends the pass without
  starting a draw. In mode one batch_draw requires STEP below the sum
  of complete child counts, at most 2Dⱼ. A saved CUR resumes the same
  draw. Consequently A ≤ 2D.
* B counts left rows opened at combine, including the root, so B ≤ D.
  One frame allowance is available per frame, plus one spare, 824
  in all. This includes frames with empty output.

### The four loops with quadratic cost

Give each insertion at index i eight steps per older slot inspected.
The twin loop tests end, then at most two loads and two comparisons,
advances and jumps. Charge the stores on the first equality and the
final test to the insertion overhead. The total comparison cost is

    Σⱼ 8 Σ_{i<2Cⱼ} i ≤ 16Q.

For each use, old_pair searches only up to COMPLETE. Each older pair
costs at most eight steps by the same two-load count. This gives 8Q.
The final test and the continuation are overhead. It is essential that
the extra records after COMPLETE do not enlarge the lookup range.

A lazy partner test uses the upper-bound branch, label load, cursor
increment and unequal branch. Reserve five steps per tested pair.
At STEP 2k test right indices below k against left k. At STEP 2k+1
test left indices through k against right k. These partition the
Dⱼ by Dⱼ square. Clipping can only delete comparisons. On a hit CUR
is stored **after** the increment. During suspension the completed
child prefixes can grow, but the first-pass partner length was already
the full scheduled length, and resumption cannot repeat an earlier
index. An unfinished demand has no test to repeat. Thus all visits,
even across the pass boundary, cost at most 5R for partner tests.

A right_out test uses the end load and check, two pointer loads,
increment, two label loads and comparison. Allow nine steps per cell,
or 9R. The terminal check is charged to the row. x31 already points
past a hit, and the hash, twins and use code preserve the combination
cursors. Exhaustion or STOP can only truncate the rectangle.

### Linear costs and control flow

For clarity, the following deliberately loose charges dominate all
instructions outside those loops. Count ordinary instructions at one
cycle, and include a spare 17 per block when transferring a step bill
to the fixed accounting convention. One can even charge the full
one-block hash cost inside the insertion allowance. No multi-block
packet occurs in the walk.

1. A seek chain begins at the first seek, after advance, after a
   mode-one insertion, or when filtered moves to the next nonroot
   frame. In mode zero an insertion goes to resume. Include any
   implementation split before the resumed partner scan in that
   insertion. The chain follows at most nine descending edges, each
   at most 18 instructions to the next seek, with a terminal dispatch
   of at most 40. In mode one it never descends. Allow 250 for each
   chain, charged to the frame at initialization or transfer, the
   advanced draw, or the insertion respectively. An exhausted demand
   jumps to full, with no stack of physical returns to pay.
2. Charge 500 per insertion for materializing the pointers, the
   packet, hash, reduction, slot writes, twin-loop endpoints, END
   update and continuation through resume to the next partner test
   if applicable. The longer tip packet has fewer than 40 instructions
   through HASH, the pair packet at most 14 from matched through HASH.
   The common reduction through twin-loop entry uses fewer than 40,
   a successful twin exit with its stores and saved dispatch fewer
   than 20, and resume through loading the draw label fewer than 25.
   Even adding 20 for match dispatch and 165 for the hash and spare
   fits 500. For the twin exit count the equality test itself in
   the loop. There is at most one following chain per insertion.
3. Charge 150 per draw for batch_draw, range setup, the empty or final
   partner test, advance and any missing draw. These straight paths
   contain fewer than 60 instructions. Allow another 100 per insertion
   for a suspended seek's range and CUR reload, since every suspension
   is created by a match with an insertion at a nonroot join. A root
   match exits instead. This also covers an empty residual scan on a
   saved cursor. The chain triggered by advance was priced in item 1.
4. Charge 150 per use for its departure from right_out, old_pair
   setup and exit, output update, STOP and one filter iteration.
   The lookup setup and terminal branch take fewer than ten steps,
   use takes seven, and a filter iteration at most eight. Charge 50
   per row for the left check, right initialization, exhausted right
   check and row advance. Tip output and filter cost at most 5·(5+8)
   per tip, paid from the frame allowance.
5. Charge 500 per frame for a full exit, finish_list, combine or tip
   initialization, final row check, filter setup and end, decrement,
   and mode change. These straight paths together use fewer than
   100 instructions before the tip allowance. The first root exit,
   possible restart and the final root exit together take fewer
   than 100 more including the branches from matched and the return.
   Use the spare frame for the initial and restart chains if needed.
   In particular the last decrement goes directly to combine at
   frame 1. It does not execute another lazy root seek.

Summing by recipient, each insertion pays at most 500+100+250,
each draw at most 150+250, each use at most 150, each row at most
50 and each frame less than 1500 even with a transfer chain.
Thus the following single bound suffices, without a separate price
for an interrupted walk or a special tail estimate at frame five.

    N = 2C + C + 2D + D + 824 = 268889
    walk ordinary ≤ 24Q + 14R + 1500 N = 4107830338
    walk blocks   ≤ 2C = 119140.

## Binding the prefix

Assume a path from treeState E through the builder and installer to the
first seek with at most 90000000 ordinary cycles and 380724 blocks.
The launch estimates in SignLogHT3Launch2752 allow this much even
through the first insertion. To use an actual prefix split at seek,
retain the earlier state and discard the later instructions. Applying
the loose inequality to the earlier state is safe. The two traces
must still be concatenated at the same state.

    total ordinary ≤ 4197830338 < 4408522852
    total blocks   ≤ 499864 < 609051
    total steps    ≤ 4198330202 < 4416094483.

The last line uses that every valid hash instruction here costs at
least one block. Equivalently use the launch instruction bound and
the walk step account directly. Construct FixedSegment by steps,
hash and next on the actual path, then weaken once. The ordinary
field in FixedSegment charges ordinary runs and its hash constructor
adds blocks. The spare allowances above only increase the bound.
There is no need to add the M5 suffix price to this estimate. Its
entire work has already been counted. A transcriber who uses the
existing M5 suffix instead must stop the preceding account at its
handoff and use the corresponding unused credits.

## Transcription plan

Keep a vector of natural counters as an additive path annotation.
Put endpoint tests outside the four loop sums. Each local instruction
lemma consumes a single straight block or one test. Split an induction
at a successful test and carry the suffix index into the next call.
For a draw with k earlier partners use the increasing ordinal of
the pair in the square, k²+i for even STEP and k²+k+i for odd STEP,
where i is the partner index. The next even draw starts at (k+1)².
In a saved state keep the ordinal of the first untested index. Missing
or clipped draws skip an interval, including at the switch to batch.
For combine use a·Dⱼ+b. Prove test bounds by telescoping these
ordinals, and twin cost by the difference of triangular numbers
at successive END counts. The only reset is the independent start
of combine, which has its own square allowance. For a full lazy node
whose remaining scan is discarded, retain an inequality.

One may attach the counters to the local witnesses in the simulation
instead of reconstructing them from a scalar SimRun upper bound.
In particular use the one-step cursor and use lemmas before their
worst-case relaxations. At a nonroot join enter use_entry1 in mode
one and preserve EntryOut.comb.head.comp through use_finish by the
untouched frame word at offset 40, as in W9's BatchDescent note.
Prove the sums at symbolic Cⱼ,Dⱼ, then sum the nine constant rows.
The final source induction is independent of the pricing proof.
