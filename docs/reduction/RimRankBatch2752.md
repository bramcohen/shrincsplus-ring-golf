# Batch the remaining stripe records eight at a time

After RimRankShare2752 keep one stripe book. For every old
leaf with key p and degree n encode p+4096(n−5). Recover p by
remainder and n by adding five to the quotient. The 572 keys
are strictly increasing below 4096 and the degrees range
from five to eight. Use the exact same makeRows inside the
existing evaluation step, mapping a list of codes to pairs
of code and row list. Batch the sorted leaves in eights.

The certificate for a block is a nonempty list of pairs
with all entries passing test on their decoded record and
quickRanks of its pattern. Check both conditions by a kernel
decision and keep its axiom report. In a selected block take
the last pair with decoded key at most the argument, defaulting
to the first pair. The nonempty premise supplies that default.
The result belongs to the block by induction on the scan,
which starts with the first element and only replaces its
candidate by another element of the list. Therefore List.all
elimination and sound with quickRanks_eq give Good for this
record, the only required proof for the Book value.

Use a balanced tree over the blocks. At a split on the first
key of the right subtree, descend left below that key and
right otherwise. On the old keys this reaches their own block
by induction on tree depth. Thus lookup on the old keys still
gets the same degree and pattern when the producer computes
the specified entries. Correctness of getK does not require
that performance condition, by book_agree. Preserve all
consumer checks.

Run `python3 -I -B docs/reduction/scripts/RimRankBatch2752.py`.
At 315d20a4c all original thresholds equal the keys after
the first, as multisets, and the in-order leaves are sorted.
Output SHA256
`adf886cd005a0f09ce6509f0649f8c81b3f69953f24890b4f1f38d7c03a6f1e7`.
Replace 43418 B surviving stripe records and 21135 B of
dispatch by 11510 B plus 12000 B for shared list machinery.
Reserve 5 s for repeated short block scans, equivalent to a
million extra scans at 5 μs. High heartbeat risk for a batch.
Four per block gives 32590 B saving instead if needed.

## Census update

| Source row | Time row | Stage | Owner | Evidence | Δ μG | Δ B | Δ s |
|---|---|---:|---|---|---:|---:|---:|
| 10.7.9.3 | 11.5.9.3 | 3 | astra-w17 | RimRankBatch2752 §Batch, after RimRankShare | 0 | −41043 | +5 |

The paper stage applies only to this proposal. No time measurement
or promotion of an allocation row is implied.
