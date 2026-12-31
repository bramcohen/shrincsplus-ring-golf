# Full column groups and membership work

Use ba77e73e238c6e12f276bce4e08786de37de61dc and the path
enumerator at 91e841ceb35b276a3a74223fa6653f6b74f3ff15.
Run `python3 -I -B docs/reduction/scripts/FrontGroupCheck2752.py`.
This supplements W17 ColumnSlots2752 at fd544f2c9. It checks the
logical key to group relation without using the address function.

Start with the independently reconstructed paths and profiles in
FrontPathCheck2752. Omit exactly the three length-three zero-gap
paths before querying profC. For each remaining path take the
interior arcs of ages at least three. Recursively enumerate the
subsets of the tail, then prepend the head to each in a second
copy. These cases partition the subsets by head membership. Equal
ages on distinct arcs must still give separate choices.

Compute the entire key of each request from the path and subset.
Use the original column and endpoint fee, the remaining ordered
arcs and the sorted deleted ages. For length d and age counts n
the multiplier is d! divided by the product of n!, times the product
of 2^(age+1)−1 over removed arcs. Removing no arcs gives multiplier
one. Keep multiplicity per key and profile index. Parse the 64-entry
pages of profC and grpC checking all branch offsets. Pop each full
key once on reading a kl literal from ColData0 through ColData16.
Require length agreement, inclusion of all requested indices and an
empty remaining dictionary. Also count excess indices and duplicates.
This checks leaf payloads only. It makes no claim about tree routing.

There are 352211 requests, 84457 keys, up to 1116 requests per key.
All 15582 groups occur. Both excess and duplicate counts are zero,
so the original profiles in each group are exactly the requested
set. A full-key lookup still needs a profile membership test.

For timing selection, count visits for linear membership by multiplying
each profile multiplicity by its one-based first position in the
group. The total is 3171193. This is an operation count assuming
one ordered scan per request, without kernel sharing. No extra
cost over the original implementation is inferred.

| Column | Keys | Requests | Visits |
|---|---:|---:|---:|
| 1 | 22489 | 105221 | 1053143 |
| 0 | 13222 | 70598 | 834218 |
| 7 | 19957 | 84531 | 758751 |
| 20 | 37 | 49 | 64 |

Column 20 suffices for a small smoke test. Include column 1 for
a timing decision. Columns 1, 0 and 7 together account for 2646112
visits. No Lean validation or additional source saving is claimed.
