# Producing the capped boot frame

## Approach

For each hash with a successful root, follow the entry call, the top
return and the selected branch to the first boot stop. Track the
selected pair itself through the copy and division. Its mark alone
does not specify the two quotients. Retain the full six-word record.

## Estimate

The entry costs four steps, the selected branch one. Copying takes
14,382 steps. The token split and count builds take at most 1,324
and 36,154 steps. Narrowing takes 3,589 and the seed call takes 30,
including its reply. Allow 33 more to reach the first scan. This
leaves 4,416,094,483 of the 4,416,150,000 steps for the top call.
The only query outside the top call is the seed.

## Proof

The pair read after the copy equals the two children selected by
the return registers. The split stores token words at 4992 and 5000
and quotient words at 5008, 5016, 5024 and 5032. All six are below
the count tables and outside the seed writes. Transport each equality
by the corresponding memory frame. The count build and narrowing
witnesses give the count invariant after the seed. Transfer the saved
path, bitmap, empty log, high table and seed words on their respective
regions. Carry the salt pad and owner buffers on [0x70010,0x710e0).

The entry, branch, copy, split, count build and narrowing run without
a query or an earlier stop. For the seed, use the ordinary preparation,
the hash step at 0x11a0 and the ten finishing instructions. Concatenate
the state and query prefixes and finish at 0x11cc. The last query has
tag two and no row. The remaining top input must relate the successful
abstract root to that same concrete pair, its return registers, memory
and common query trace.

## Lean cost

Separate the count and window checks from the boot frame. The count
module needs the copy, token and count results and the loaded path.
The window module needs only the slice and fetch lemmas. Its finite
validation covers 99 + 65 instruction positions once. Every ordinary
run then uses the same induction on the supplied step derivation.
Reuse both results through imports. Do not reduce a whole interpreter
run or enumerate the possible hashes, counts or addresses.

At the seed boundary use the existing preparation and finish results
for 19 and 10 instructions. Compose two prefixes and a single query.
The six token locations need six rewrites of one frame lemma. The
rest of memory uses quantified interval bounds. Each transfer has
constant proof size in the trace length. The final step arithmetic
reduces to the single inequality
`4 + n + 1 + j + 3619 + 33 ≤ 4416150000` with
`n ≤ 4416094483` and `j ≤ 51860`. Keep the path-to-payment
implication in its own module so the boot proof does not import the
payment comparison.

## Connecting the successful return

Fix the key, message and hash. Suppose the abstract root is the pair p.
The top correspondence must supply a return state t with nonzero x10,
the same pair in the two selected records, the buffer equality BootSpan from entry
and the top postcondition for the mark of p. It must also give a path
from the tree entry to t with the ordered queries of the abstract root.
An existential postcondition allowing rejection alone cannot establish
these premises.

Apply the hit field at nonzero x10. It identifies the returned tree and
provides the chosen records, zero log and seed words. The interval
[0x70010,0x710e0) lies in the unchanged region [0x6210,0x80000) of
Front in SignLogHT3LeafSeek2752.md. Pass its restriction directly to
Returned. This permits changes in the leaf scratch. For each query of
the path, membership in the root calls implies membership in the root
footprint, and the root common-query theorem applies. Use the independent
fixed-segment price to bound this very path. Its two prefix projections
now have the same length and query list required by the boot proof.

The conversion uses one path price, one buffer equality, and
two footprint lemmas. It does not unfold the search, the heap, the
fixed-segment induction or the hash function. Keep the path price
outside the conversion so the same statement accepts a shorter direct
bound. No enumeration of the root outcomes is necessary.
