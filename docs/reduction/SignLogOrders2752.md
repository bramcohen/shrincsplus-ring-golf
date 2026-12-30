# Nested search orders for the 2,752 failure log

## Approach

Keep the old and the enlarged square on the same input lists. Use
[the alternating discovery order](../../src/Alias29PortDisc.lean)
for both, drawing no offer answers until the order is fixed. Feed
the priced prefix to FirstPass. Keep a separate event for a shortage
at a changed join as in [prefix projection](FSOwnerPrefix2752.md).

## Estimate

| Row | Old child | New child | Priced O | Limit N |
|---|---:|---:|---:|---:|
| Owner | 9667 | 12250 | 722181 | 1150000 |
| HT0 | 10611 | 11800 | 898520 | 1100000 |
| HT1 | 9270 | 9270 | 1090041 | 1090041 |
| HT2 | 10988 | 10988 | 1328199 | 1328199 |

The enlarged join allowance of 1/8192 in CapsRedesign does not
justify charging an enlarged shortage to Rates.loss. For example,
with two matching pairs at the old cap, an added entry on each
side matching nothing, and a new target of three, the old count
succeeds and the new one fails. The initial two pairs remain valid.
Run `python3 -I -B docs/reduction/scripts/SignLogOrders2752.py`
for a finite order check and the repeat allowances.

## Proof

In half-step 2j add the left entry j and pair it with right indices
below j. In half-step 2j+1 add the right entry j and pair it with left
indices through j. The first 2m half-steps depend only on entries
below m on either side. Extending the two child lists exactly
preserves this prefix, including when the execution stops before
the enlarged limit. Each pair is discovered once. Distinct child
values and injective packing therefore give distinct draw indices.

Let E cover old shortages and R cover repeated retained values. Off
their union the old square has at least O matches. The enlarged
order truncated at N then has at least O elements, and taking its
first O yields exactly the first O of the old square. If all enlarged
counts also succeed, its length is N. Otherwise no extension to N
is needed for the priced claim. Failure of the ordered refusal
scan with budget 14 implies failure of every initial segment, by
failed_take. Apply DirectRows.refusal to the length-O prefix.
The simulation premise is on the actual available order, which
can end between the two limits.

For the shortage allowance, an owner uses the old profile bill
and an HT uses the simultaneous fixed-site bound on the projected
slots. The within-list pair count is below 2^30. An equality of
retained words implies equality on 119 uniform low bits. A union
bound therefore costs at most 2^(-89), below both extra allowances.
Independence between tests is unnecessary. The comparison of
actual nondraw coordinates with these slot events and the implication
from the machine failure to the ordered scan are separate inputs.

## Lean

SignLogOrders2752 constructs the order and its FirstPass projection.

The four 64-bit payload words are the low and high halves of
each retained 128-bit label, left then right. Equality of the four
words recovers both labels by division with remainder. The consumer
indexes payloads by an arbitrary equivalence, so apply its inverse
to these words. Applying the forward equivalence in Header.answer
recovers the four words exactly.

### Pricing from slot witnesses

A slot projection is an equivalence to the selected coordinates
times a nonempty remainder. For an event covered by a test on the
first factor, monotonicity, transport by the equivalence and uniform
product projection bound its probability by the test probability.
The equivalence can vary between tests.

For an owner node with profile head (b,m), use two disjoint sets of
m coordinates with alphabet of size 2^b. The uniform match-count
bound is short b m n for target n. Bound the union with the two
child events by adding the prices of both subtrees. This gives
the recurrence of Uniform2754.Shortage.loss, so each of the three
profile bills bounds its event. For the upper trees use the fixed
sets of JoinTails, including their incomplete-block allowance.

For repeats, take a set of at most 2^30 ordered representatives of
distinct slot pairs, one per within-list pair. Each equality test
has probability at most 1/2^119 on independent slots. Use the union
bound once over this set. No uniformity after conditioning on
success of a previous test is required. SignLogOrderLoss2752 keeps
the projection and event coverage explicit.

### Additional shortage for the extended order

For the owner, stop the recursive certificate after the four
changed levels. The last changed level has modulus 256 for width
16 and 16 otherwise. Either price is bounded by the sum of the
two nonnegative allowances in CapsRedesign.

HT0 has two changed levels below the root with power-of-two
moduli. For the root, swap in an independent uniform residue at
each of the 120-bit coordinates, keeping the original remainder
as the new residue wherever its block is complete. This permutation
preserves the product law. On the two disjoint sets of 11800
coordinates the original count agrees with the padded count
unless some coordinate is in the last incomplete block. Their
total correction is at most 23600 times 124 divided by 2^120.
Add the costs of the two child subtrees. SignLogOrderExtra2752
bounds these additional events by 1/8192 independently of the
old-prefix certificate.
