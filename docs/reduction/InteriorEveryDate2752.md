# PhysicalDate at every source of the history program

This is the program choice for 6.2.2.5.1.3. Use the types at
5efba78c4 with the mark and admits of 28d1f6740, blocks from
InteriorBandInputs at 415c12ba0 and the order of modes in that
note. Write F=j/4 and λ=257/256. The two targets in SourceCheck
are, for g = program (16·2^k) q (guardRate rate) w,

    ∀ s, PhysicalDate phys H p (scaled g firstDate λ) addr F s
    ∀ b < 11, b ≠ F → ∀ s, PhysicalDate phys H p g addr b s.

Here w is constructed below, not an arbitrary nonnegative matrix.
The comparison of the local sums with stored matrix fees is the
separate EntryFit obligation. No inference of nonnegativity from
Fits is needed.

## Changes at a flag

The block read at index 10−b is block b by reversal of range 11.
It has the first bit exactly at F and distinct flags from the
stated range or [0,2,4,6]. mapM success preserves this list.
For a nonzero code d let its target be j+d for d≤6, and
j+(d−6) for 7≤d≤12. Free and forced codes have disjoint ranges.
Every local code is in 1..12, its target has quotient b by four,
and it occurs at most once per flag. Indeed its offset within
the block is forced by the remainder of its target. Deletion
of a forced code when the arrival slot is zero preserves uniqueness.

For each b the second component of stateAt b has distinct keys,
all nonzero and at most 12, each with target quotient at least b.
Induct downward from the empty list at 11 using state_step.
At a first block qflagStep returns no changes. Otherwise the
extra keys are exactly those of the next state followed by the
local keys for this flag. qaddChange appends a new key or
extends its existing value list without changing the keys.
Induction over both folds proves the claim even when the same
key occurs at different flags. For one flag the two parts are
disjoint by target quotient. Including the plain head, the
alternatives thus have distinct first projections even at F.

Consequently for ChangeSource with fixed d there is only one
(op,W). For old, carried finds exactly that entry by uniqueness.
At plain and old take stored mode zero and emit respectively
change 0 and d. At localOp take stored mode d and emit change 0.
Thus flagsAt (b+1) at the emitted code is W in all three cases.
This proof applies before testing any rate or advanced vector,
so a collision of two advanced vectors with distinct d is harmless.

## Local arrays and the physical row

For each installed b,f,stored mode r and actual incoming count c
take the elementary nonnegative local weights of the matrix
comparison, **before** the count scales, the first mixture and
the handoff. Index them by actual outgoing count h, side ε and
the admission test m. Sum the weights with those three outputs
to get A(b,f,r,c,h,ε,m). The side is discrepancy from quiet,
not a copy of the incoming flag. Use the two actual sums, not
the two separate numerical allowances. In the notation of
[InteriorHistory](InteriorHistory2752.md) §§5–6 these weights
are products of the nonnegative local choices, allowances after
positive part, and multiplicities. They include the first-date
local operation but no first rate. There is no intervening
division by the probability of reaching this source. Set an
empty sum or an out-of-domain entry to zero. Thus every A is
nonnegative, including at unused flags, counts and modes.

Define the uncompressed row at b,f,r,c,l,m on side ε to be

    ∑ h ∈ range 29 with index (b+1) h = l,
       A(b,f,r,c,h,ε,m) · scale (b+1) h / scale b c.

Take phys = History.pool of this row. This is precisely the
grouping for the EntryFit comparison, adding over incoming
counts of equal index **after** the displayed ratio. Both
components of every row are nonnegative, since the scales are
positive. For an unreachable incoming count one may keep the
same nonnegative upper terms used by the comparison or use
zero when there is no summand.

## Emitting states

At a source s read d,f,c literally. For each available transition
above emit a destination with the specified change, flag
(2f+ε)%8, count h and bit m if b<10, false otherwise.
At b=10 keep only m equal to the incoming bit. Require goodEnd
on destinations at 11. These restrictions implement
[InteriorTailMark](InteriorTailMark2752.md). One can also delete
terms outside the supported histories. Use a common deletion
test on source and destination for all mixture components.

Let U x be the resulting sum of A at destination x for that
transition. Read side x from the low bit of the destination
flag. Since the modulus eight is even this recovers ε. The
actual count h is the destination count. On nonzero terms addr
agrees with the raw destination, including at 11. The mark is
exactly m by construction. With stored mode r take the step
weight U x / scale b c. This choice has the required link by
the code lookup above. For cost, use side_ratio, expand U and
exchange the finite sums. Each retained term contributes to
exactly one destination in its own count bucket, mark and side.
The sum is at most the uncompressed row on that side, by
restoring deleted nonnegative terms. Apply poolStep since c≤28.
This gives PhysicalStep for every transition, including a
transition emitting nothing. In the latter case the link is
vacuous and every cost is zero on both sides.

## Assembling w

Take H f i d to be the installed first mix digit divided by
p.front, with zero defaults for missing indices and flags.
Uniqueness of block F and its flag lookup makes this unambiguous.
MixFit is equality. These H are nonnegative.

* For a missing source flag, missing ordinary change, or nonzero
  incoming change at F set every outgoing weight to zero and use
  inactive, also after scaling. Do the same off the date range.
* At b≠F with flag and change present set w b s = U for that
  change. Use ordinary with the unique source, the step above,
  and scale_up. At d=0 only plain is possible. The incoming
  address is literal because b<11.
* At F with code zero define the component at key (d,v) by
  U divided by the source scale for the unique change with
  that key, zero off the list. ChangeSource.entry and uniqueness
  ensure this is the step just proved for **every** source
  witness. Set the unscaled rate at d to λ · H f (index b c) d.
  Take w F s to be the source scale times mixture with those
  rates and components. Apply scaled_first. The cap is equality
  even at codes outside the list, and the unscaled mixture
  comparison is equality. The scaled program pays H exactly.

All rows are nonnegative. Using the maximal allowed first rate
only enlarges the sum relative to the supported first payment
bounded by the handoff comparison. This choice requires no
recovery of a physical rate on unreachable sources. On supported
traces the pending code follows compulsory_code or released_code
and the flag recurrence is the emitted one. A positive forced
arrival has nonzero slot price, so its local entry is present.
Quiet tail flags give the stored boundary flags. The last two
marks agree and trace_end gives goodEnd on the paid support.
Thus the construction retains all terms needed by the history
comparison. The separate local bound, handoff comparison, support
and terminal payment still have to use these same arrays.
