# Independent check of the three allocations

Pass for the planning arithmetic at bramcohen/astra-w23-census
b3555ab1ac1aae372968161601c930cc3cc951ba. This is an accounting
review of AllocationProof2752 and AllocationCheck2752 only.

I ran the checker in isolation on its two Markdown inputs from
that commit. It reports 585 rows, 193 groups and 179 leaves.
I separately selected terminal groups by testing for the absence
of a strict descendant with the same dotted prefix, excluding
G0. For each group g take those terminal groups whose identifiers
start with g followed by a dot, including g itself if terminal,
and take all terminals at G0. I recomputed the byte sum, time
sum and maximum individual slot budget on each of these sets.
All 193 triples agree with the ledger. In particular the terminal
counts are 105 under G1, 51 under G9 and 23 in total elsewhere.
The source sum is 28520448 bytes and the duration sum is 30600 s.

I also checked the three charge references in columns 13–15
of each of the 585 census allocation rows, counting id as
column 1. All point to the same group as the identifier suffix,
with G0 for the three roots and G3.1 for the six detail rows.
For G3.1 the two detail rows describe one allocation of 524288
bytes and 490 seconds. The detail rows in the ledger's measurement
tables have different widths. They supply no extra capacity.

The checker's primary tests are for the allocation column and
parent relation. It skips rows outside its exact widths. For
example changing all three charge references of 10.7.3.2 to
@G3.3 would leave its target test unchanged while charging
the wrong group. No such mismatch occurs at this revision.
Recheck the references on any later ledger or parser change.

With strict gates, the unallocated whole-byte capacity is
33554432 − 28520448 − 1 = 5033983. If all serial work including
overhead uses exactly 30600 seconds, uncharged gaps must total
less than 5400 seconds for the serial upper bound alone to prove
a strict time margin. For memory the maximum slot target of
10 GiB times two simultaneous slots plus 4 GiB of residual
usage gives 24 GiB with equality. This gives no strict memory
slack. Coverage of every page and absence of swap remain premises.
The accounting check establishes no feasibility claim for any
group or for a complete verifier run.
