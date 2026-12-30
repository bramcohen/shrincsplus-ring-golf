# Capped owner menu review

I checked SignLogCapChildMenu2752 at 25ffd3d737 against that revision's
two images and its execution and storage interfaces. These are paper
verdicts for an installed entry with the specified cache invariant.

## Image windows — PASS

I ran SignLogCapChildMenu2752.py. The inclusive interval from 0x6da8
through 0x7160 has 239 words. Adding the three disjoint 25-word stubs
gives 314 equal words. Neither 0x136c nor 0x8ce8 is a source PC in
these windows. The three HASH sites are 0x6fbc, 0x70a4 and 0x7110.

## Menu bound — PASS

I also walked the decoded control flow with each side taking a half
hit or one of four quarter hit patterns on a half miss. Combining
the 25 pairs of patterns with both degree bytes in 0…7 gives 1600
paths. These are control choices, with no claim that every pattern
is realized by a particular installation. Lengths range from 104
to 1706. The eight checks take 16 branches and exactly three mark
stores in total. Thus the chain costs 44+175+16+3+5=243 steps.
A cold side costs 817 and the fixed entry and root cost 22+50.
HASH counts once per occurrence in this step metric.

## Stub and twin scan — PASS

The first seven instructions call the menu with return address p+28.
The suffix takes three setup steps. A miss costs at most seven per
record, including the advance and back edge to word 10. Exhaustion
then takes one test and at most four exit steps. A match instead
costs nine steps through word 18 and at most four exit steps after
at most n−1 misses. These give 7n+8 and 7n+9 respectively, with
only exhaustion possible at n=0. Adding 7 and 1706 gives 7n+1722.
The 2000 allowance covers the menu component.

## Prefix and storage — PASS with the caller invariants

At aligned chain PCs the proposed rank decreases by at most one.
The two targets at 0x713c have ranks 6 and 9. Those at 0x714c
have ranks 32 and 5. Rank one at the indirect return permits any
destination. For a path of length k≤R(start) each source after
i<k instructions has rank at least k−i. It therefore has the same
fetch and a false ownerStop. Apply this separately at the counted
cuts, resetting the bound at each cut. For the rest of the menu
and stubs, split at every control instruction with the known
postcondition. Prefix.ordinary and Prefix.hash preserve the same
states on the installed image and Prefix.trans adds the lengths.
The final destination need not have a false stop predicate.

The quarter key uses the nonce only. Check its low 32 bits at +48.
Each half stores both pointers in that word. A half miss writes
the two fields while cold. Done preserves the link word and other
live slots, so both quarters survive the half chain. The selected
halves at 0x6f60 and unchanged position give the premises of tip_eq.

Keep the caller's zero-twins invariant explicit. ChildInsert.tipStored
requires s.getReg .x26 = 0 as well as the old records, current list
equation, live index and Nodup. Neither OwnerMenu.Entry nor absence
of a duplicate implies that register premise. On a miss OwnerTip.flag
preserves the incoming value. This qualification affects the zero
flag conclusion, independently of the prefix and step bounds.
