# Join collisions in the 2,752-byte tree search

For **one fixed tree** of HT0, HT1, HT2 or HT3, the probability of a repeated
full node in distinct allocated slots of any one producer is at most
$2^{-86}$. This is a paper argument for the table algorithm in
[the tree generator](../../generators/ht3_image_2752.py), including the key
tree HT3. It also gives the weaker $2^{-80}$ wherever that is the requested
allowance. The FTS owner tree has a different base case, discussed below.

We count even slots later deleted in recovery. A shared pointer may occur
in both logical lists for free. We never require A ++ B to be duplicate-free.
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

## From completed lists to allocated slots

Fix the tree, table g and exterior inputs. Use [JoinClean.scan](../../src/Uniform2752JoinClean.lean)
with the actual endpoint preparation f below. For **every** callback
history satisfying the [buffer contract](../HypertreeImage2752.md),
assume `NoTwins T f g 1 (JoinRows.layout T.layer)`. We show that no
producer ever allocates equal full values in two slots, sets a twin
flag or loses an entry to filtering. This is an invariant of the
generator loops under the specified HASH and callback semantics.
A Lean refinement of the RV64 instruction trace remains separate.

**Initial state.** Take f to execute the endpoint preparation of
`leaves` on the base table, including the fixed secret inputs. At
`endpoint` chain i writes three words at x28 + 24i. After the last
chain the nine words from chain plain+6 onwards go to
TRIPLES + 72 times the leaf position. The destination advances by 72
per leaf. Thus `TRIPLE` in each tip frame reads exactly f's three
endpoints at the path index above. These writes finish before `_frames`.
The tree routine saves the tree word in CONTROL+8. At entry and on
callback continuation `_ports` restores x5 = 0, the packet address in
x10, length 64 in x11, the reply address in x12 and packet word 1.
Each query writes all seven remaining packet words.

Frame j is at META + 64j with parent floor(j/2) and children 2j, 2j+1
for joins. The assertions in `_frames` separate triples, frames, control
and lists. For cap c the next allocation starts 72c bytes later, after
2c slots of 32 bytes, c pointers of four bytes and 4c spare bytes
after STOP. The exclusive end LISTS + 72 times the sum of non-root
caps is 0x74d0f0, 0x7b8880, 0x7b0840 and 0x4d7210 respectively for
HT0–3, by summing the row widths in `ROWS`. In particular every
lower-tree list lies below the callback preservation limit 0x7b8880.
Normalize a slot
address p locally to (p − START)/32. The list bound below 0xfcf000
makes the 32-bit pointer stores exact. Initially END = START,
LIMIT = START + 32c, USED = OUT = START + 64c and STOP = OUT + 4c.
STEP, CUR and the global twin indicator x26 start at zero. The root
has no slots. We use its STEP separately below.

**Contents.** Write A and B for the two body lists returned by
`scan.run` at a producer. By unfolding `NoTwins` at its parent we have
`Clear` (equal reads on A ++ B imply equal bodies) and `Unique`
(no repeated read within either list). A slot represents its tip nonce
or its ordered left and right references, with the packet specified
above. At a tip the next nonce is (END − START)/32. At a join x17
always points left and x18 right, including on an odd draw.
`reduce` stores word 0 and the masked part of word 1 extended by
word 2 modulo 131, exactly `decode`. Its label uses x14 before this
extension and weight ((2^64 − 1) mod m + 1) mod m. The product plus
the low residue fits in 64 bits. Every
listed modulus above 131 divides 2^64 and thus gives weight zero.
Otherwise the weight and low residue are at most 130, giving a sum
at most 130 times 2^56. This agrees with `agree`
even on 119-bit tips because their parents have modulus one.
Labels and full values are immutable. Only equality of **both** LO
and HI in the scan of earlier slots can set TWIN or x26.

**Suspension and completion.** Induct over successful insertions and
cursor moves, using completed child A lengths nx, ny as fixed bounds.
At a join let out be the pairs already inserted in order. Use
[JoinCursor.Inv](../../src/Uniform2752JoinCursor.lean) with the
completed child label test and the producer cap.

* STEP = s, CUR = 0 represents `Inv` at s with empty remainder.
  During lazy descent the parent stays here. Each completed draw has
  received one new slot from the indicated child, so at the next
  request the children have supplied ceil(s/2) and floor(s/2) slots.
  A child can itself be waiting for a descendant. No unreturned draw
  advances any waiting frame. On return `resume` in the generator
  reloads the parent, flips bit 6 of the child frame address to get
  its sibling and starts at the sibling's START.
* Draw s uses slot floor(s/2) on side s mod 2. The partner bound is
  floor(s/2) + (s mod 2). After a successful lazy draw the two
  available lengths are floor((s+2)/2) and floor((s+1)/2).
  Child prefixes give the same test on these slots, so `lazy_draw`
  establishes `Inv` at s+1 with the full matching step pending.
  During `partner` the pending list consists of matches from x16 up
  to the exclusive bound. A mismatch removes no pending match.
  A match stores the address **after** that partner in CUR and
  `emit` moves the head to out. Thus nonzero CUR at STEP = s
  represents `Inv` at s+1 with that suffix, possibly empty. On scan
  exhaustion `advance` writes s+1 and clears CUR.
* By the Lean lemma `resume`, out is always a prefix of the first
  scan. Mapping to bodies gives the A prefix. Hence `Unique` rules
  out twins on each insertion. Tips have the same prefix property
  directly by nonce order. This proves the child prefix premise
  inductively, starting with all frames empty.
* A blocked request transfers to batch without consuming that draw.
  Descending heap order completes both children first. For nonzero
  CUR the already available draw and partner range are unchanged.
  For zero CUR, `batch_draw` stops at nx+ny using COMPLETE, or uses
  `draw` with the partner bound clipped to the completed length.
  An absent draw now contributes an empty step. At cap or exhaustion
  `finish` identifies exactly A. The write COMPLETE = END freezes it.
  This argument never infers a completed length from a blocked request.

**Recovery.** At tips A = B and `tip_out` lists each slot once.
At an internal producer induct on the number u of emitted B entries.
The vector from OUT to USED names B.take u in order. The physical
store from START to END represents

    A ++ ((B.take u).filter (fun b => b ∉ A))

in order, with one pointer per body. This holds at zero. By the
child invariant the nested OUT loops enumerate B child entries in
left-major order. Their matches give exactly the next B body up to
the cap. By `pack_inj`, equality with an A body means equality of
both full child values. Child `Clear` and the one-pointer property
turn this into equality of both physical references in their respective
child spaces. The converse follows by stable reads. This is precisely
the test in `old_pair` over [START, COMPLETE). B indices need never
agree with A indices.

On a hit `use` appends only the old address. On a miss the body is
absent from A and, by `Unique`, from the preceding B prefix. The
new slot therefore has a different full value from every allocated
slot by `Clear`. Appending its address preserves the invariant.
There is room because each list has length at most c. The loop stops
at STOP or after the final row, and `filter` copies every pointer
because all flags remain zero. This closes the induction including
allocations that would be compared before filtering.

Consequently an observed first duplicate on insertion, even before
any refusal or deletion, contradicts `NoTwins`. Apply `JoinClean.covered`
and `JoinAll.other_le`, or directly `JoinClean.twin_le`. There is no
conditioning on an earlier clean prefix or on the callback history.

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

For HT0–2, on a path to exhaustion with credit left, every callback
has returned zero. Each offer decrements credit once. Return 4 stops,
other nonzero returns accept off twins, and a zero return with zero
credit ends the budget. None is exhaustion with credit left.
`_offer` saves x4, x6, x7, x17, x18 and x26 through x31 in CONTROL
starting at offset 24, reloads x3 and restores those registers. Thus
after `_ports` the lazy loop resumes past the matching partner via
CUR, or `right_out` continues with the advanced x31. The saved step,
frames and child slots survive by the buffer contract.

Use the actual root STEP r at transfer. The waiting request has no
partner yet. Every step below r has run through its final partner.
Thus the earlier offers are precisely `JoinOffers.earlier` with the
stable label test on normalized physical slots. Indeed the step of
(x,y) is max(2x,2y+1), below r exactly on the rectangle of widths
ceil(r/2), floor(r/2). The two address comparisons in `combine` skip
exactly this rectangle. Let L,R be the normalized child OUT vectors.
Both are duplicate-free by recovery and `Unique`. Reading through
them gives the logical B streams in order. Consequently each matching
B index pair corresponds bijectively to a matching row of L,R, by
mapping its indices to the two pointers. Hence on exhaustion the
callback sequence is `JoinOffers.offers`, and
[JoinOffers.exhaustion](../../src/Uniform2752JoinOffers.lean)
gives strictly fewer B matches than the offer cap.

HT3 has no callback or credit. Off twins its first lazy match selects
immediately. If lazy search blocks, `combine` scans the whole B product
without the rectangle skip and selects its first match. Reaching the
zero-pair fallback therefore implies zero B matches, below the HT3
threshold one. Neither argument requires r = min(2s,2t+1) for completed
A lengths s,t. For instance r = 33 consumes only 17 and 16 entries,
compatible with later lengths 25 and 25.

For HT0–2, failure thus implies some `Reads.short` or `other`. The lemma
`Reads.cover` supplies the separate rounding remainder using
`short_or_incomplete` and `any_incomplete_le`. HT3 uses `Top.Draw`
instead. This is an argument for
the specified scan, leaving its RV64 simulation separate.

## Owner row and scope

This argument uses the original `ROWS`. With the larger HT0 widths
11,800 and 2,540 in `fs_owner_layout.py`, the first two combined sizes
are 47,200 and 10,160. The first exceeds the 43,952 root capacity of
`JoinAll.other_le`. Applying the completed-list argument there would
require a new layout and root split.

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
