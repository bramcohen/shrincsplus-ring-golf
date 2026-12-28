# Join collisions in the 2,752-byte tree search

For **one fixed tree** of HT0, HT1, HT2 or HT3, the probability of a repeated
full node in any one producer list, including its recovery work, is at most
$2^{-86}$. This is a paper argument for the table algorithm in
[the tree generator](../../generators/ht3_image_2752.py), including the key
tree HT3. It also gives the weaker $2^{-80}$ wherever that is the requested
allowance. The FTS owner tree has a different base case, discussed below.

We count the calls that create the entries, even entries discarded later.
The largest root sees up to 10,988 entries **per child per pass**. Using
one `JoinClash` for that entire root would violate its size hypothesis.
We will use at most 1,018 groups of at most 10,988 addresses each.

## Addresses

Fix the layer t, tree word T (zero for HT3), secret inputs and independent
coins. Let G be the uniform table from 512-bit packets to 256-bit replies.
This is the one-block restriction of the oracle. Every address below
has the same block count, so its packet alone identifies the query.
Other independent draws can also be carried in the prefix. Number the heap
from 1, with N leaves, maximum depth D and tips N through 2N−1.
Use N = 512, 992, 512, 412 and D = 9, 10, 9, 9 respectively. A producer
is any vertex except the root. Its parent consumes its list.

Write an address as the actual one-block `mkQuery` with eight little-endian
64-bit words. Word 1 is T. Word 0 is

    256 kind + 4096 t + 2^16 index + 2^28 level + 2^33 nonce + 2^40 mask.

This follows from `_ports`, `_frames`, `_tip` and `_pair`. Compare
[`wireCircuit`](../../src/Alias29TreePackets.lean) and the HT3 specializations
[`tipQuery` and `joinQuery`](../../src/Top2752Scan.lean).

* At tip j use index j−2^D for j ≥ 2^D and j+N−2^D otherwise.
  These ranges partition [0,N). Level is zero. Enumerate nonces from zero
  to the tip cap minus one (caps 8, 3, 8, 5). Kind 1 carries the three
  chain endpoints, each as its low two words in order with bit 128 in
  the corresponding mask bit. HT0 and HT3 use this address directly.
  For HT1 and HT2 query it first, then use kind 9 with **the same nonce**
  and zero mask, the four reply words and two zeros. Even equal first
  replies at different nonces give distinct final packets.
* At internal producer j of depth d use kind 2, index j−2^d, level D−1−d,
  zero nonce and zero mask. Words 2 through 5 are the left then right
  full node, low word first within each, followed by two zeros.
  The root itself offers or selects a pair and makes no such call.

Let l be 119 for doubled tip outputs and 120 otherwise. The full node of
a final reply a is

    v(a) = (a mod 2^l) + 2^l ((floor(a / 2^128) mod 2^64) mod 131).

See [LeafAnswer.node_nat](../../src/HypertreeLeafAnswer.lean) and
`PathMerge.parent_value`, also [denotes_leaf and denotes_parent](../../src/Uniform2752AddressMap.lean)
for their low projections. This number is below 2^128. Thus the internal
payload loses no bits. The header fields fit (index below 1,024, level
below 10, nonce below 8, mask below 8). Reading words back by `query_word`
recovers the producer from kind, layer, tree, index and level, and recovers
the ordered inputs at an internal producer. In particular the sets of
possible final addresses for different producers are disjoint. The initial
coefficient and chain calculations in `leaves` use PRF tag 1 or circuit
kind 0, outside all those sets.

## Selecting the calls without seeing their answers

For a consumer j reserve the two children's entire final packet classes γ,
including every possible payload. They have the same l since N is even
and the children are siblings. Expose G off γ. Run the following deterministic
completion separately for the two children. It computes the addresses that
can occur, regardless of how many offers the caller accepts or refuses.

1. Complete strict descendants bottom up, retaining both their completed
   lazy lists A and their recovery lists B. At tips A and B use the nonce
   order. At internal vertices A is the capped stream from `_read`.
   Draw left at half-step 2x and right at 2y+1. At each draw try older
   opposite entries in increasing order and keep matching pairs. The
   match compares the low field modulo the row modulus. For completion
   use the children's A lengths s and t', half-steps below s+t', skip
   missing draws and clip partner ranges to available entries, exactly
   as in `batch_draw` and `have`. Stop at the output cap.
2. For B take the capped left-major matching pairs from the two child
   B lists. Reuse an A entry on equality of both child pointers. This is
   `combine` through `use` in `_batch`. For this computation ignore twin
   flags and omit the filter. Keep the pointer identity of reused entries.
   Compute values normally at strict descendants. At each of the two
   reserved producers stop at the packets for A and B, before reading
   their final replies. For a doubled tip its kind-1 query is outside γ.
3. Concatenate A and B for each producer. Keep repeated packets in this
   list. The event compares only **distinct** packets, so repeating one
   does not introduce a comparison of that packet with itself. Selection
   reads no answer or twin flag on γ and is defined even on bad tables.
   Pad unused slots with a fixed member of γ. This may enlarge the event
   used for the upper bound and preserves every required comparison.

Why does this cover the running program? A lazy request resumes the saved
half-step and partner cursor. Each pair (x,y) is tried only at
max(2x,2y+1), because that is when its later endpoint arrives. The cursor
is saved past the partner before returning a match. By induction on
height, the entries actually delivered by either child are prefixes of
its A. Every successful draw through half-step r has consumed r+1 entries
in total, so r is below s+t'. On a missing draw the lazy pass suspends
before scanning that draw. Completion resumes at precisely this cursor
with the completed child prefixes. Consequently interruptions cannot
change A. The batch loop visits larger heap indices first, so it has
both completed children before constructing B. Neither scan uses its own
output values for matching. Root feedback can shorten the work and
cannot change these lists. This argument needs only the two scans'
specified order and preserved tree buffers, as in the
[callback contract](../HypertreeImage2752.md).

For the first discrepancy caused by a twin, all lower lists used up to
that comparison are unfiltered. Their distinct entries have distinct
values. At a tip the nonce distinguishes entries. At an internal vertex
two different pairs of pointers therefore give different ordered
payloads. An identical pair within A or within B cannot recur by the
enumerations above, and across runs it reuses the old pointer. Thus two
separately stored entries that trigger the first twin flag come from
**different** packets in the selection. This proves containment, including
a lazy refusal and a deletion during recovery. It does not condition the
probability calculation on absence of earlier twins. Equality of matching
residues alone is an intended match and causes no loss.

## Product split and count

For each j separately take P to consist of the exposed table and, at
every address in γ, the unused bits [l,128) and [192,256). Use the
equivalence

    G ↦ (P, q ↦ (word2(G q), G q mod 2^l)).

Here word2 is bits [128,192). Insert the four disjoint bit ranges in
their original places to invert the map. This gives exactly
`P × (γ → Clash.Limb l)` with uniform product measure. Use the explicit
bit order above, since a cardinality equivalence such as
[`limbEquiv`](../../src/Uniform2752LimbSet.lean) alone need not preserve
the node. Equality of v is equality of `Clash.limb` by quotient and
remainder modulo 2^l. This is a separate split of the original draw for
each consumer. The residue split of `Reads.draw` need never be inverted
to obtain fresh independent bits after observing residues.

The selected addresses are fixed given P. Hence
[`JoinClash.collision`](../../src/Uniform2752NetworkClash.lean) applies
by `pr_equiv`, `pr_prod_le` and [groupClash](../../src/Uniform2752Clash.lean).
The raw limbs are independent uniform at distinct addresses. The reduced
nodes have the mod-131 bias already accounted for by `limbCard` and
`pairClash`. For a single fixed group of up to 32,768 slots the same
fiber argument with `collision_le` gives the weaker bound directly.

From `ROWS`, summing two runs for each of two children gives the following
upper bounds. Compare [Trees.counts](../../src/Uniform2752Trees.lean),
[widths](../../src/Uniform2752JoinTails.lean) and [Top.row](../../src/Uniform2752TopScan.lean).

| Tree | Consumers | Root slots | Largest other group | Groups after splitting |
|---|---:|---:|---:|---:|
| HT0 | 511 | 42,444 | 9,720 | 538 |
| HT1 | 991 | 37,080 | 9,132 | 1,018 |
| HT2 | 511 | 43,952 | 9,928 | 538 |
| HT3 | 411 | 28,732 | 5,968 | 438 |

At the root split the padded list into eight blocks of 5,494 slots,
padding to 43,952. Take the unions of every two different blocks. Every
pair lies in at least one such union, even within a block. These 28
groups replace one consumer. All other consumers take one group each.
Therefore `network_collision` bounds their union by
$1018 · 2^{-96} ≤ 2^{-86}$. No independence between groups is needed.

## Feeding the lower-tree shortage cover

Use the union above as `other`. The `Cover.ofClash` shortcut indexes
clashes by charged sites only. Instead use
[Reads.cover](../../src/Uniform2752AnswerJoins.lean) with the following
selection. Take failure here to mean an enforced twin refusal or exhaustion
of eligible pairs before the offer cap with no callback acceptance or
callback stop. Running out of the offer budget after making all the
offers belongs to the offer-scan estimate.

At each [charged site](../../src/Uniform2752TreeSites.lean) enumerate γ
in packet order and take the inclusion of that enumeration as
[Pool.addr](../../src/Uniform2752AnswerBits.lean), with width 120.
Both producers are internal, even at HT1's last charged depth. From
`Pool.View` use only the outside component. Compute the B **packets** of
each producer before reading their answers, as above. If both lists have
the prescribed child width and distinct packets, return their slot sets.
Otherwise return the first prescribed number of slots in each respective
class. To see that there are enough, vary the first payload word from
zero through 10,987 with all other payload words zero and the producer
header fixed. Allow the whole syntactic packet class in γ, regardless of
reachability. The headers disjointly separate the sides. This defines
`Reads.select` on every view. The fallback test examines packet identities,
never output equality at the two reserved producers.

Off `other`, prove by induction from the tips that if no charged
`Reads.short` holds, each B list reaches cap. Tips supply their nonces.
Full joins have modulus one and enough pairs by `Trees.valid_ht`.
At a charged join, the induction hypothesis and distinctness argument
give the real sets, so no fallback occurs. By `Pool.split_apply` and
`low_val`, `Fixed.short` counts exactly the generator's matching pairs
against the threshold in `Trees.layout`. The label computation in
`_pair` uses the masked high word of the low field and the weight
2^64 modulo the row modulus. Thus the count suffices, and retaining
old pointers changes neither the count nor the values. This is the
bottom-up implication of [Trees.root_short](../../src/Uniform2752TreeSupply.lean).
At the root the threshold is the offer count by `root_offers`.

It remains to count root callbacks. On entry to recovery with root
half-step r, a child request failed before that step's partner scan.
The root already tried all pairs in the rectangle of the first
ceil(r/2) left and floor(r/2) right entries. Indeed the discovery step
of every such pair is below r. Recovery preserves those pointers and
skips exactly the B pairs inside that rectangle. Every skipped match
therefore accounts for a distinct earlier offer. Every other B match is
offered unless the callback stops, accepts or the offer count is reached.
This gives at least the B match count up to the cap, even when the two
passes choose different lists. Compare [Lemma 3.1](LoopExitsNote.md).
Hence failure implies some `Reads.short` or `other`. The lemma
`Reads.cover` supplies the separate rounding remainder using
`short_or_incomplete` and `any_incomplete_le`. This is an argument for
the specified scan, leaving its RV64 simulation separate.

## Owner row and scope

For a single owner group with the same split and at most 32,768 entries,
`collision_le` gives the $2^{-80}$ premise of `FreshRetry.owner_loss`.
For an entire searched FTS tree use the existing owner argument.
[OwnerCovers](../../src/Uniform2752OwnerCovers.lean) identifies
`ftsShape2752` with the searched shape by `fts2752_is_tr`. For 16 owners
`goodn_fail_tight` already includes the sparse collision charge,
giving $23/2^{36}+2^{-86}$, and `goodn_fits` places this inside layer
zero's loss. Do not add another collision charge there. The menu root
uses the two half values and owner in the kind-5 packet. Its list index
is absent, so the HT nonce argument would be invalid for that menu.

All probabilities above are for fixed tree coordinates or coordinates
selected independently of the reserved functions. For repeated visits
to the same fixed tree the completion already covers every prefix.
For a tree chosen using its own replies, a visit-conditioned estimate
requires a separate argument. In particular the prefix here is a
projection of the original table, never the transcript of a successful
or failed previous visit.

## Lean proof map

[JoinAll.other_le](../../src/Uniform2752JoinAll.lean) gives the $2^{-86}$
bound for distinct selected packets with equal full values anywhere in
the fixed tree. It allows any deterministic combining function of the
modulus and decoded child streams, and any endpoint preparation using
the base table. The following steps explain the inputs to that theorem.

1. [JoinPackets.fields](../../src/Uniform2752JoinPackets.lean) recovers
   the producer, nonce, mask and payload using `query_word`.
   [JoinHeap](../../src/Uniform2752JoinHeap.lean) proves uniqueness of
   the tip and internal coordinates. [JoinProducer.Tree.inject](../../src/Uniform2752JoinProducer.lean)
   combines these into disjoint producer classes. Each slot specifies a
   side, an eight-way nonce, an eight-way mask and six payload words.
2. [JoinReplay.Rules.select_eq](../../src/Uniform2752JoinReplay.lean)
   fills the reserved slots with zeros and proves invariance under changing
   those replies. `Tree.actual` discharges its two premises by `tip_eq`
   and `below`. The former handles the first hash of doubled tips and
   `base_of_header` admits coefficient and chain packets into the base
   table. The latter uses the fact that strict descendants of the two
   producers have indices at least 4j.
3. [JoinSplit.denotes](../../src/Uniform2752JoinSplit.lean) gives the
   ordered word2/low-field identity.
   [JoinTable.other_le](../../src/Uniform2752JoinTable.lean) passes from
   list membership to padded slots. [JoinNetwork.other_le](../../src/Uniform2752JoinNetwork.lean)
   covers the root by the 28 block pairs and calls `network_collision`.
   [JoinRows](../../src/Uniform2752JoinRows.lean) verifies the required
   sizes by enumerating the consumers with their actual child shapes.
4. To supply the HT0–2 shortage cover, specialize the streams to
   [the two scan orders](../../src/Uniform2752JoinPairs.lean). Supply
   `other` and `other_le` from `JoinAll` to `JoinTails.Reads.cover` on
   `Trees.sites`. Its remaining premise is the recovery implication above.
   The constructor supplies the draws and rounding remainder.
   `Cover.loss_le` consumes the resulting cover. HT3 has a separate
   match law in [Uniform2752TopScan](../../src/Uniform2752TopScan.lean).

The collision theorem concerns the completed streams. To use it for an
execution one also needs the implication from an observed twin to two
different selected packets. In particular the theorem alone says nothing
about a program that stores the same pair twice instead of reusing it.
