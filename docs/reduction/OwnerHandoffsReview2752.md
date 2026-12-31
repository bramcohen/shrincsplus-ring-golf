# Audit of the two owner executions and the boot handoff

## Rows and front

I checked SignLogA5Rows2752 at 8c3dc0150b and SignLogA5Front2752 at
54051441a4, including the stronger projections in SignLogA5Front2752.lean
at df1d0b9c9e. The local arguments hold.

The stamped implication quantifies over the place after choosing the
run. Frame preserves 4096, so the second implication uses the same
place and the middle state from the first. In the header the position
occupies bits 8 through 55 at most. Dividing by 256 and reducing modulo
256 recover the position and 231. The seed, pair and link windows split
at 113, 157 and 182 respectively. Their port calls use the same header
even though the remaining words may differ. Each ordinary subrun
contributes an empty list. Each hash contributes its own singleton.
The induction needs equality of the block debit across the row boundary,
but never equality of the two trace lists. Stamped.trans and
descendStamped preserve the endpoints needed for the copy.

The physical salt uses the same natural subtraction since subtracting
1 then i equals subtracting i+1, including at saturation. The jump on
the other side goes to 0x69cc. The row and installation allowance is

    807293 + 32853187 + 24580 + 3519 = 33688579.

Thus the physical residual is 666311421 and the isolated residual
is CYCLE_LIMIT less 33688580. The 359 belongs outside the physical
700000000. Prepending requires a separate right budget, since a bound
by CYCLE_LIMIT alone gives no room for the jump. The later firstSeeks
uses tracedSearch to supply the extra physical frame and model good
run. InputStorage suffices for counts alone. The physical high frame
in TracedSearch does not give a high frame for the model by projection.

## Path slots

SignLogA5Slots2752 at b406226bf2 gives a valid induction conditional on
the new producer bounds. Here are the four successive prefix lengths
after the top, HT2, HT1 and HT0 strips, from SignPathCursor.

| Profile | Top | HT2 | HT1 | HT0 |
| --- | ---: | ---: | ---: | ---: |
| 0 | 7 | 15 | 24 | 32 |
| 1 | 7 | 15 | 23 | 31 |
| 2 | 6 | 14 | 23 | 31 |
| 3 | 6 | 14 | 22 | 30 |

The final entry in each row is ownerStart. Thus slot j = 35−j
never saturates on a stored index. For q below strip length m,
m−(q+1)+1 runs through m down to 1. Depth zero supplies no bound
for these reads. With low zero and high 2^64−1 the value is
2^128−2^64 > 131·2^120, as required for the counterexample. At each stage transport the prefix through
body, preserve indices below start by lower_keeps, extend by lower_strip
and encoded_field at the actual stage.first and pairs, then use reveal.
The last prefix is definitionally Stored. SavedSlots.move separately
requires 0x1900, 0x1908 and 4368 along with Span. The decoder equality
for the owner row is needed in addition to preserving word 4368.
At df1d0b9c9e handedStep still gives sourceBounds, TopBank and nextBank
without the positive-depth strip hypothesis. The induction alone does
not discharge it.

## Offers

SignLogA5Offers2752 at 425b302d8f checks out as a strengthening of
Ready.total and Ready.ordinary (callback sources at a8d359b9f1).
The two header words certify permission at zero. Equality of the
query also needs the four child words. With a common reply, equality
of target decides drawn identically and equality of pad decides the
screen refusal limit identically. Split on status before eliminating
Done.exit, since Exit.stop itself allows a four.

* For four, use the separate refused suffix on both sides. It takes
  13+1+3 steps, giving at most 12240+17 = 12257 and returning zero.
* For zero, equality of count synchronizes the test count−1 = 0.
  In the nonempty case debit supplies equal decremented counts.
* For one, Veto equivalence gives two vetoes or two selections.

The initial 2+20+17+1 steps are already in the body bound. For an
ordinary return the total bound is 12265. Retain stack, memory and
trace when proving the strengthened result. Ready.total alone drops
information in the four case. The owner Outside excludes the spill
range [0x100010,0x100070), so offerFrame does not preserve the offer
count itself. This is consistent with debit. The decoder count cells,
log, seed and high banks are disjoint from that range, the other Away
exceptions and 0x2008. At a zero return the residual is 49−45 = 4.
At selection it is 84845. A resume needs the actual continuation on
the two reached states.

## Owner banks

SignLogA5OwnerBanks2752 at df1d0b9c9e correctly separates the obligations.
On failure carry Kept through the physical prefix and compose it with
the memory identities of cutAt (0, 4 or 9 steps). Rewrite at owner_result
to reach the actual halt state. A count frame alone cannot do this.

On selection the isolated Prepared consists of header, buffers and
salt. Changing 0x800010 to 2 leaves these intact and contributes
2·2^128 > 131·2^121 to bank 0 0. For 21 by 54 alternatives the last
index is 1133, the last word starts at 0x806a48 and the exclusive end
is 0x806a50. The listed ten capacity groups contain 822 nodes and
sum to 59570 records. Hence 0xc0000 + 72·59570 = 0x4d7210.
This separates the record interval from the isolated bank, as does
the split-mark lower bound 0x830000. It remains necessary to prove the
other startup frames and to retain the isolated high frame through
the rows and traversal. The physical bank cannot substitute for it.

## Boot to launch

SignLogCapChildLaunch2752 at a8d359b9f1 holds pointwise. BootPaths
applied to the successful pair gives a single frame, time, safe calls
and span. Its front supplies Started, so launch_eq.1 rewrites the boot
state under h. The time hypothesis includes the 33 steps of firstScan.
Apply startup_eq_first with pc, state, counter and paid from that frame.
Each width-54 cell has address at least 0x28200, so first_mem preserves
it. Transport frame.counts.1 and use owner_startup on the same frame.
OwnerStartup.primed with the given pick supplies the post-jump data.
Only its second projection is needed. Construct the actual prefix under
the chosen owner hash from the fixed state. Unfolding ownerState then
requires exactly the reference carry equality. This proves the boot
premises for the normalized argument, leaving the seek-specific
hypotheses and the carry equality to its caller.
