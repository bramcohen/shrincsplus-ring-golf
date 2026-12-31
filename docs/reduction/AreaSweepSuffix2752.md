# End-aligned area sweeps and sparse dyadic reads

G6.2, unchanged D and price. Two changes to AreaBlocks §6.
The row count also corrects the optimistic D8 to D16 sensitivity.

## Schedule

For real length L let N=2049−L. Both side arguments lie in
[0,N), since the right argument for y is N−1−y. Partition
ceil(N/D) blocks into groups of size S **starting at the end**.
Only the first group may be short. For a group starting at
block t with next block boundary u use Y0=tD, top=min(uD,N)−1,
with the original S digits even in the short group. For y
in this group put b=⌊y/D⌋−t. Then

    b<S,   Y0≤y≤top<Y0+SD,   Y0+bD=D⌊y/D⌋.

Use this group function on the block index in Sw.tab and val.
For any two positions sharing a block the selected sweep and
digit coincide. This matters for a common F across a block.
In goodMk only the changed fields top and Y0 need checking.
Use the displayed inequalities in sideAt, then outIdx with
index top−y. The sweep still starts at row zero, with the
same true anchor for each accessed digit. Thus sweepFwdOK
and outEq give the required inequalities independently for
each side. Regenerate the outputs, check the guards also
on unused digits and recheck billOK. There is no assumption
that changing the layout preserves a failing packed guard.

This schedule minimizes row count for a fixed number of
contiguous groups with at most S whole blocks each. With i
groups remaining the boundary must leave at most iS blocks,
hence must already reach block max(0,ceil(N/D)−iS).
Every internal boundary attains its lower bound.

## Gather support

For e>0 let R be its low bit, A=start e=max(0,e−2R),
c=max(0,A−g). For c=0 the only possible read is the seed
at zero. For c>0 the full list of eligible r in [c,e) is

    c,…,A, followed by A+1,A+2,A+4,…,A+R.

Indeed r>0 contributes only if start r<A. Every r≤A in
the range qualifies. Write e=(2k+1)R, so A=(2k−1)R>0.
For r=A+t with 0<t<2R and t≠R the low bit of r is the
low bit of t, since t is not divisible by R. Thus start r<A
exactly if twice that low bit exceeds t, equivalently t is a
power of two. At t=R, r is divisible by 2R and qualifies.
This proves the list by the readRow branches. Row zero at
e=0 is excluded because the range is empty.

Keep each shifted read at its **original** exponent (r−c)VW.
Use gatherEq and erase zero summands to obtain equality of X.
In the step induction all earlier rows match the original run,
so equal X gives equal cost, prefix, guard, output and next row.
No change to the digit or prefix proofs. A list implementation
can skip stretches of rows by matching only the list spine,
never forcing an omitted row's contents. An alternative finite
support proof checks the same offsets once per e≤2047 with
the original start definition, independent of the lane.

## Costs and correction

Run `python3 -I -B docs/reduction/scripts/AreaSweepSuffix2752.py`.
SHA256 of stdout is
`ad1834014e26c40e24ee34fc16d1150257870cfb78878078c996947a066977a0`.
For S=20 and L=9,16,24,32, the generator's original two-side
row counts are 29056 at D8 and **17536** at D16. Thus even
with constant per-row cost, 10080 s becomes 6083.52 s,
not 5040 s. End alignment at D16 gives 15216 down to
14978 rows respectively, or 5278.68 to 5196.11 s at the
same assumed D8 rate over 56 lanes. For L between 9 and 32
the counts are nonincreasing by the schedule formula.

For L=32,D16 the second change omits 108972 of 605203 reads
per lane after alignment. At 55 μs saved per omission (half
the AreaBlocks read cost to allow for traversal), 56 such lanes
save another 335.63 s. For L=9 the corresponding figures are
102446 and 315.53 s. Do not extrapolate to an unknown lane mix
without counting it. At fixed D16 against the corrected regular
schedule, the L=9 example saves about 1120 s, or only 77 s
against the prior optimistic 5040 s. The L=32 example saves
about 1223 s, or 180 s against 5040. Neither is measured.
Use 0 μG and +24000 B for the two changes, medium proof risk,
high time uncertainty. Keep the original D trade price if
changing D. Do not also credit Horner savings on omitted reads.
The observed similar times for both D values remain a warning.
