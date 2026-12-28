# Upper sampling from completed calls

This supplies [the record and law hypotheses](Uniform2754WorkerThreeIssuedLeaves.md#2-record-and-law-hypotheses)
with a new choice W* of the four witness predicates.
Use the same address blocks, source table, installed draw,
decoder and reader. The change concerns which completions
can certify a failure and how to choose higher records,
including at places that never issue.

The proof is conditional on the local image results specified
in §§2–4, the lower sampling results in §5 and, for the mask
bounds, the first-pass premises in §6. It gives a finite
probability argument on paper. It needs no distribution for
the time or outcome of a whole tree search.

## 1. The conditional law

Use [the comparison domain](Uniform2754WorkerThreeJointLoss.md#21-the-domain-and-the-indexed-coefficients) with all
[one-block queries](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2754ImagesDomain.lean#L10-L15) in
D = [runDomain2752 opponent](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752RunDomain.lean#L34-L44).
Allow the extra honest calls on D⁺. Write

    K = (ρ,sk,x) ∼ avgKeys nu (original D),
    M = 2^256,    F = 131·2^121 − 33.

Here ρ is the [installed raw table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752MachineTransfer.lean#L130-L139),
sk the uniform secret and x the uniform **source** before
installing ρ, with normalized owner blocks. Write a for a
layer, tree and leaf, c for a column there, and T for its
last index. Suppress a,c on individual steps. The start X₀
is a polynomial evaluation. Write Zⱼ for the full answer
at step j−1 and Xⱼ for its projection, 1 ≤ j ≤ T.

For each group h of g leaves let Aₕ be its nₕ = 2g+1 field
coefficients. The hidden sources are

    H = ((Aₕ)ₕ, (Z(a,c,j))_{a,c, 0<j<T}).

Use the following exposed data B on the **source** of
the free-word permutation.

* Include the full final answers Z_T and thus all endpoints.
  Include the tree records, the frozen ordinary blocks and
  the key data of §3, the carries and availability of every
  higher path. Compute the W* mask from records as in §5.1. Include the lower data of §5, in
  particular the physical status vector. Include the player
  tape, independent background, high salt parts and any
  independent unused array entries. Include also
  the message fibre choices, salt starts, option table and
  service tape drawn as in §5.
* Leave out the raw installed coefficients, H, the packet
  locations derived from H and any assembled table using
  them. Leave out all explicit openings and test results.
  In particular B excludes K, the realized serviced log,
  the event of a successful sign, `All` and the win event.

For every supported value b and every assignment h′ to H,

    Pr[H = h′ | B = b] = (∏ₕ F^(−nₕ)) · M^(−k).                  (1)

Here k counts triples (a,c,j) with 0 < j < T.
In particular the interior Xⱼ are independent, with masses

    Pr[Xⱼ = u + 2^121 v | B = b]
      = #{w < 2^64 : w mod 131 = v} / 2^185                         (2)

for 0 ≤ u < 2^121, 0 ≤ v < 131, and zero elsewhere.
The interior Zⱼ are uniform. The projection in (2) has two
different positive masses. At j = T the label is already
given. At j = 0 any nₕ distinct starts **within a group**
are jointly uniform on the field. Thus after fixing at most
2g other distinct starts there, an unexposed point costs
1/F per field value. This last assertion uses the average
over ρ. At fixed ρ even the first start is determined.

There are two further laws. At fixed ρ,sk the assembled
ordinary upper table has independent uniform entries.
Conditional on the preparations **including H** but before
the service tape, the free answers are jointly uniform on
their remaining addresses. Section 5 uses the second law
to preserve the first and to preserve the entire mask.

## 2. Draw the chains before locating their replies

Use the [column geometry](Uniform2754WorkerThreeUpperInputs.md#1-claims-at-the-call-boundaries) on the full
[indexed rectangles](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2754ImagesLayout.lean#L7-L12), including unused
tree numbers in the 10-bit field. This convenient enlargement
is optional. It assigns no new legal place.

| Layer | Trees | Leaves each | Columns | T at c = 0 | Other T |
|---|---:|---:|---:|---:|---:|
| 0 | 1024·512·412 | 512 | 21 | 53 | 53 |
| 1 | 512·412 | 992 | 22 | 42 | 42 |
| 2 | 412 | 512 | 21 | 53 | 53 |
| 3 | 1 | 412 | 22 | 41 | 42 |

Each group uses its own [indices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2754ImagesAddress.lean#L6-L32)
and the first nₕ base-F digits of the corresponding replies.
By [the group calculation](Uniform2754WorkerThreeIssuedLeaves.md#23-the-input-law-for-a-group) every
coefficient vector occurs. The uniform layout followed by
a uniform draw in its fibre therefore gives the first
factor of (1). The evaluation points 22r+c+1 at offsets r
are distinct in a group. Apply [start_wise](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/AltField.lean#L112-L140)
to nₕ points and marginalize for smaller sets. Raw words
inside a fibre need no independent-coordinate hypothesis.

For fixed ρ,sk reserve a separate class for each (a,c,s),
0 ≤ s < T. Use [the chain fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752PacketClassifier.lean#L80-L91)
including the full tree word. Layer, leaf, column and step
start at bits 12, 16, 28 and 33. The low twelve bits vanish.
The mask starts at bit 40, so it leaves the step field
unchanged. Include all operands and allow unused encodings
in the class. Different classes are disjoint. They miss
the coefficient, tree, judge and key requests of §3.

Draw all Zⱼ, **including** Z_T, as independent uniform words,
separately from ρ and sk. Set

    Xⱼ = Zⱼ mod 2^121 + 2^121 · ((⌊Zⱼ / 2^128⌋ mod 2^64) mod 131).

At s prescribe the true packet with reply Z_(s+1). Its
inputs are Xₛ and the indicated earlier endpoints, with
padding as in [the chain loop](Uniform2754WorkerThreeUpperInputs.md#31-packet-order).
Fill every other cell independently and uniformly. In this
description one may first index the other words by their
rank in the complement in any fixed order.

To invert, read the table in increasing c within each leaf
and increasing s within c. The start follows from ρ.
Folded operands use only finished columns at this leaf.
Hence the next prescribed position is known before reading
its answer. Recover that answer and the complementary list
in the same class and proceed. This is a bijection for
each fixed ρ,sk. A table on N such cells has mass M^(−N),
including when some projected values or full answers
coincide. Formula (2) follows by counting the low 121 bits
and the independent third limb.

In these coordinates the entire array of **final** full
answers is independent of H. The next step uses only its
endpoint triples, never the positions of those answers.

## 3. Partition by successful local records

### 3.1 Blocks and inputs

Use [the fixed sets](Uniform2754WorkerThreeFailureScope.md#22-the-arguments-of-the-lean-mask) and
[their disjoint placement](Uniform2754WorkerThreeFailureScope.md#3-placement-and-keep), with
[the common classes G](Uniform2754WorkerThreeJointLoss.md#21-the-domain-and-the-indexed-coefficients).
Separate the HT3 computation from the three final key calls
within G. Use the actual judge layer in bits 8–11, since
[the classifier's offer parameter](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752PacketClassifier.lean#L66-L80)
uses bits 12–13. Each block below contains all choices of
operands for its sites, including the nonce and the second
call at a double tip. At a non-top tree include the whole
judge table for its associated higher leaf. This gives
the same J(i) as in the four local rows, with HT3 added
separately. For p = a + 512(b + 1024(c + 512d)) the order is

| Tree | Tree number | Judge in its block | Fixed before the block |
|---|---|---|---|
| HT3 | 0 | None | Its endpoint triples |
| HT2 | d | Layer 3 at (0,d) | Its triples and the HT3 carry at d |
| HT1 | c + 512d | Layer 2 at (d,c) | Its triples and the HT2 carry at c |
| HT0 | b + 1024(c + 512d) | Layer 1 at (c + 512d,b) | Its triples and the HT1 carry at b |
| Owner | p | Layer 0 at (b + 1024(c + 512d),a) | The HT0 carry at a |

Here a,b,c,d are place digits of ranges 512,992,512,412,
and a judge address lists (tree,leaf). The last row uses
the separate lower construction. In the first four rows
write e for the tree layer and number, its ordered last
three endpoints at **every** leaf, the indicated judge
address and incoming carry when present, and the fixed
control parameters of the image. In particular e omits
the leaf chosen for saving marks and the time remaining.

### 3.2 Which records to use

At any e consider **all** completed invocations of this
tree in genuine successful signs with these inputs.
Include earlier attempts in those signs. Allow all raw
coefficient tables, keys, messages and ordinary data on
D⁺, using the physical execution of
[the change of base](Uniform2754WorkerThreeRebase.md#21-the-permutation). Keep e fixed.
This defines a set once for each e, independently of
the draw to be classified. It does not ask whether a
particular draw has a successful extension.

Project an invocation onto the following local data.

1. Keep the sequence of all examined tips, joins and
   judge calls in its block up to return, with requests
   and full replies. Include discarded examinations, both
   calls for each double tip and all refused offers.
   Preserve repeats in this sequence. Let r be the partial
   map of replies, counting a repeated address only once.
2. Keep the return value. On a one keep the selected
   records, links, nonces, sibling values and the ordered
   pair, with the accepted judge word and carry if present.
   The links give a path to **every** leaf of this tree.
   Omit the witness, the auxiliary selection of marks,
   the chain interiors, elapsed times and outside history.

We use the following local comparison, including when a
completed zero is compared with a one.

> At equal e, if two such invocations have equal answers
> on the intersection of their examined addresses, their
> projections agree.

Here is the specialization of the image arguments needed
for this assertion. Start after forming the endpoint triples.
Use [steps 2 and 3 of the invocation comparison](Uniform2754WorkerThreeSignerVisit.md#61-two-occurrences-of-an-address)
with [the live frames](Uniform2754WorkerThreeSelection.md#6-repeats-and-identification-on-the-examined-part), the
[callback](Uniform2754WorkerThreeUpperInputs.md#5-the-callback) and the
[repeated-visit argument](Uniform2754WorkerThreeUpperInputs.md#6-repeated-visits).
Here we use those two steps **after** triple formation,
so the original assumption of a common key and table can
be dropped. The tree and layer select the port setup,
frame geometry and counter caps, with the fixed image
parameters. A first tip uses a site, nonce and endpoints.
A second tip also uses the first reply. A join uses
its site and earlier ordered entries. The callback uses the
judge address, carry, ordered root entries and counters.
No tip, join, judge or callback packet, port setup or
counter cap at this stage carries any key, salt or message
data outside e and the common replies. The leaf chosen for
marks affects private writes alone. Thus the initialization
and live data at the first selection event agree.

At a common prefix a new request is determined
by those data and the earlier answers. If the event makes
a request, both invocations examine that address, so the
intersection hypothesis supplies the next answer. This
applies also to the second tip packet determined by the
first answer. At the callback use the same higher leaf
and tree, input carry, ordered pair and counters. Equal
results and live state give the same continuation or
return. The comparison skips mark stores private to one
invocation. At a successful return use the common selected
links of [the root selection](Uniform2754WorkerThreeSelection.md#5-selecting-at-the-root).
The finite comparison ends with equal projections.

This uses only completed calls and the indicated local
execution assertions. It does not require the two witnesses
to share a global history, the same fuel, or even a
successful extension of the union of their partial maps.
In particular the argument makes no assertion that a run
still finishes after changing an unrelated reply.

### 3.3 The partition

Take the distinct projections with return one at e. For
each include the cylinder

    [r] = {v : J → Ans | ∀ q ∈ dom r, v(q) = r(q)}.

Two intersecting cylinders would give agreement on all
shared requests. Section 3.2 makes their projections
identical. Count each only once, irrespective of how
many signs or global tables witness it. Complete the
partition by **singletons** for every v outside this
union. There is no need to evaluate the search on v.

For an enabled tree select its record by this partition.
Start with HT3 enabled. Enable a child tree precisely if
its parent has a selected success, using the path in that
record to the child's higher leaf. The path determines the
carry from the opposite tip by
[the path writes](Uniform2754WorkerThreeSignerSlots.md#42-three-kinds-of-write) and
[newCT](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752ScreenCensus.lean#L24-L41).
Visit all legal children. For a disabled tree take the
singleton partition. A singleton used for lack of a success
or for disability freezes the whole block with no target.
A success keeps exactly r on this block and leaves the rest
free, even if the current full sign would never visit it.

For every higher leaf address a at layer ℓ > 0 the next
tree has number σ_ℓ by [the address identity](Uniform2754WorkerThreeUpperInputs.md#6-repeated-visits).
Define D(a) to be its accepted word **on every selected
success**, whether or not a is ever issued. Otherwise
record absence. At ℓ = 0 use the isolated owner at p with
its carry tₚ from the HT0 path, zero if that path is absent.
Use its accepted word on a finite successful return, also
at an inactive success, and absence otherwise. The
[inactive record](Uniform2754WorkerThreePhysicalMenu.md#34-an-inactive-record) determines this
outcome too. Only an active ticket with all higher records
can use these words to open chains.

For enabled e the mass of each success atom is M^(−|dom r|).
That of each remaining singleton is M^(−|J|). Conditional
on a success atom all omitted entries are independent
uniforms. For a disabled block no entry is omitted.
These are counts under the original uniform law on J.
Induct down the layers. Given earlier records the new
partition is determined before drawing this block. A
later choice uses only records and endpoints, so it
places no restriction on earlier free entries. Equivalently
for a consistent list of atoms their joint preimage is
the product of those atoms, by induction in the same
order. Their witnesses need never occur together.

### 3.4 Key calls and remaining cells

Use the selected HT3 pair, or the zero pair if absent.
Prescribe [merge and the two repeats](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Alias29PkQueries.lean#L19-L42)
at this pair, taking the full answer at each stage as
the input to the next. Draw these answers independently
and fill the complementary cells freely. The three
headers are distinct. The merge has height 8 above the
nonroot HT3 joins and neither repeat has a tree kind,
by [the linked headers](Uniform2754WorkerThreeReaderLinks.md#32-the-two-concrete-families).
Inversion in stage order gives the uniform product law
as in §2. Use the resulting key and the
[argument token](Uniform2754WorkerThreeMaskCosts.md#2-a-single-decoder-and-two-disjoint-ranges) of the chosen pair.
The default has no obligation to agree with key generation
in the absence of a successful sign.

Give unused ordinary upper addresses outside these blocks
and the chain classes independent fixed background answers.
Retain the separate treatment of **every candidate seed
placement** in [the public read rule](Uniform2754WorkerThreeDeepRead.md#32-unframed-first-reads).
In particular the fixed-reply set in this construction is
disjoint from **every** chain-step class. Both its identity
and its replies are determined without H. A prescribed
chain packet is never added to this fixed-reply set, even
when its full final answer is exposed.

## 4. A witness depending only on the fixed set

### 4.1 Definition on arbitrary tables

At ρ,sk and any y on D, install ρ at the indicated positions.
Use the inverse in §2 to compute all endpoints. Classify
every tree as in §3. These are functions of this table.
In particular the partition at e uses the fixed collection
of projections there, even if e has no witness.

For each of top, suffix and branch set W*(ρ,sk,i,y) true
exactly when the tree is enabled and there exists a completed
**zero of that tree** in a successful sign with

* the same e, and
* the entire block J(i) equal to the current block of y.

Use the range of witnesses of §3.2, including earlier
paid misses. The sign may have different hidden starts
and different higher blocks. The zero must be a return
of the whole call. A refusal by its judge is insufficient.
On a success cylinder this predicate is false. Indeed a
zero on this full block agrees with the successful record
on every common request, contradicting §3.2. Everywhere
else the block is frozen, so we can use this exact
existential test without revealing a free word.

For each owner set W*(ρ,sk,p,y) true iff the isolated
zero-base routine at tₚ on the normalized block of y has
**no finite first exit with return one**. Use
[the full physical bit](Uniform2754WorkerThreeRebase.md#4-the-physical-search-in-normalized-coordinates) including the
[enlarged block](Uniform2754WorkerThreePhysicalMenu.md#21-the-addresses).
The predicate includes nontermination. The
[leaf field](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752FailureMask.lean#L118-L136) adds its own
`clear` test. Clearance alone does not assert availability
of higher records. For example, an enabled tree with no
success record and no zero witness contributes no failure
to its row.

### 4.2 Agreement, replacement and actual signs

At fixed ρ,sk write

    F₀(i) = G ∪ (all blocks strictly higher than i) ∪ J(i).

Take F = F₀ on upper rows. At an owner p use
F(p) = F₀(p) ∪ Dₚ, where Dₚ consists of all the
[deep packets](Uniform2754WorkerThreeDeepRead.md#21-the-independent-sources) at p, all operands included.
These are one-block queries in D. They have low byte
231 and row 2 through 45. They miss every owner block,
whose only packets with this byte have row 0 or 1.
Thus this enlargement respects [own and apart](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FailureMask.lean#L52-L60)
and changes no upper exclusion.

In detail, at fixed sk the [bank recursion](Uniform2754WorkerThreeDeepRead.md#22-one-independent-reduction-at-every-deep-location)
starts at row 45 with σ and zero, then uses only earlier
degrees at the same site or the two children at p in the
next row. All children are in range by doubling below 2049
and reduction modulo 2049 thereafter. So Dₚ gives all 8n
row-two values. At each of the 4n sites, for each of five
nonces, both the zero-base and actual pair in the
[switch](Uniform2754WorkerThreeRebase.md#21-the-permutation) belong to Lₚ. Every other
owner access, including every unary, join and layer-zero
draw, lies in [Bₚ](Uniform2754WorkerThreePhysicalMenu.md#21-the-addresses) ⊆ J(p).
As Lₚ ⊆ Bₚ, this covers both directions of the switch.
For the normalized predicate in §4.1 one can even use F₀
alone. It already has the zero-base table and asks no
bank question. Enlarging F fixes the physical comparison
as well and leaves this predicate unchanged.

If y and y′ agree on F(i), installation and the chain inverse
give identical endpoints since G contains every chain and
coefficient class. The HT3 record is the same. Induction
through the strictly higher rows now gives the same
enablement, higher inputs and t where required. For an
upper i the current block is the same and the two tests
range over precisely the same set of witnesses. At an
owner the isolated test has the same normalized answers
and carry. Hence in **all four rows**

    y|F(i) = y′|F(i)  ⇒  W*(ρ,sk,i,y) ↔ W*(ρ,sk,i,y′).             (3)

The existential over y′ in [field](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752FailureMask.lean#L76-L86)
therefore collapses to this predicate, with y itself as
witness in the reverse direction. The same applies inside
`leafField`. The placement and exclusions are unchanged.
Thus [field_keep](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752FailureMask.lean#L87-L91) and
[leaf_keep](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752FailureMask.lean#L138-L153) apply directly.
Changing one block preserves the other addresses in its
row. For an owner change it also preserves every higher
failure. There is no assertion about lower rows after
a higher replacement.

For a concrete layout require **inclusion** of the whole
paper block in J, in addition to the stated exclusions.
For example [positionOf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2754TransportBottomDriverOuterServiceAddress.lean#L33-L42) includes
[Ring.packet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2754CallsAddress.lean#L12-L25) with degrees 0
through 6. These packets have degree field 1 through 7
and row below 2. Hence the
[unary class](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752PacketClassifier.lean#L71-L77) also needs
the place read from word zero divided by 256. At
[this layout revision](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4895020199da6c7a649c48de51bc18b57653596a/src/Uniform2752MaskClasses.lean#L129-L140)
`placeOf` covers the quarter and half classes but omits
that case. The [updated placeOf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2e2123b64e7c6912a70679ccd71ca1ebd24d1e43/src/Uniform2752MaskClasses.lean#L130-L140)
now includes all three. The abstract [Layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752FailureMask.lean#L94-L102)
used here requires the inclusion just specified. Extra
same-block entries in a larger disjoint layout cause no
change. Ignore them in the predicates and include them
as independent unused nondraw entries in §6.

Consider **any** genuine successful sign on the physical
table, even if its existence was unknown when classifying
the blocks. Its chains give exactly the endpoints used
above by §2. Its HT3 success witnesses a record containing
the current HT3 table in its cylinder. By uniqueness that
record is the one selected. The selected pair gives the
actual key calls by [the key comparison](Uniform2754WorkerThreeSignerVisit.md#22-comparison-with-key-generation).
For each paid visit, success of the parent gives the
actual path and incoming carry at the child. Thus the
child is enabled with exactly e. Its completed one in
turn selects its record and excludes W*. A completed
zero witnesses W* with the current **whole** J. No
normalization changes J. This proves the induction also
for visits before a retry.

At an owner reached in such a sign the three upper
addresses are clear and tₚ is the actual incoming carry.
[Physical replay](Uniform2754WorkerThreeRebase.md#41-equality-through-the-reached-prefix) identifies the bit
on a completed invocation. These are exactly the mask
implications used in [the issue proof](Uniform2754WorkerThreeIssueLog.md#41-existence-before-sampling-the-message-answers).
All paths and the D(a) used on an issue therefore agree
with the selected records. This proof applies afresh to
a different table. It needs no preservation of the signs
that reach a particular address.

## 5. Joining the source and moving the free words

### 5.1 One exposed sigma-algebra

Here is a precise choice for (1). Work on the finite draw
before any filtering. Use the independent placements and
lower coordinates of [Deep read §2](Uniform2754WorkerThreeDeepRead.md#2-draw-the-addresses-after-the-labels) with
the following order. A background entry for a reserved
cell, if generated, is an independent unused word. Never
include an assembled chain table as background.

1. Draw ρ and the chain words as in §2. Draw the nonchain
   records as in §3. Given the final answers the latter
   draw uses only independent block randomness. It includes
   the frozen singletons and key calls. Compute the upper
   predicates using §4.1. On a success no full block need
   be known to evaluate its predicate.
2. With the resulting carries draw the normalized owner
   statuses, activities, records, variable labels and full
   prescribed words as in [Physical menu §§2–3](Uniform2754WorkerThreePhysicalMenu.md#22-conditioning-on-the-physical-statuses).
   Include the prepared functions at **all** their arguments.
   Draw the deep labels and their prepared functions as in
   [Deep read §2.2](Uniform2754WorkerThreeDeepRead.md#22-one-independent-reduction-at-every-deep-location). Use only these
   labels to obtain the row-two bank. The status includes
   successes on the inactive branch. Compute the leaf
   field from the statuses and clearance. At no point
   is the existence of an actual sign tested on this draw.
3. Use independent background, extra coefficient entries
   **by index**, high salt parts, source placeholders and
   the player tape as in [the joint construction](Uniform2754WorkerThreeJointLoss.md#22-conditioning-for-the-quote-averaging-for-the-input-fees).
   The [extra indices](Uniform2754WorkerThreeRebase.md#3-supplying-the-higher-data-before-the-key) are the complement
   of the installed index set, determined before drawing ρ
   or placing it at σ. For any assignment z on r such
   indices, its conditional probability given **any**
   supported ρ is M^(−r), by the independent extension.
   Summing over the raw fibres under nu gives the same
   probability given the group coefficients. Hence this
   part of B is independent of them, including when indexed
   values happen to agree.
   From the resulting mask and argument token use the
   actual message fibre and option laws, independent fresh
   starts and the independent tape. On unusable keys use
   the corresponding unconditional physical message draw.

Take B in §1 to be exactly the tuple of final answers,
the records of step 1 with all fixed ordinary replies,
the normalized and deep data of step 2 and the indexed
or independent draws of step 3. Include no seed positions
or secret halves. Derived paths, carries, words D(a),
public key and mask are functions of this tuple. Use the
finite sigma-algebra

    𝓑 = { B⁻¹(S) | S ⊆ range(B) }.

This is the conditioning in (1). Sum over **all** remaining
coordinates in each fibre of B. In particular sum out
the raw choice in each coefficient fibre, secret halves,
unused witness choices if any, and old free words. There
is no conditioning on a particular list of chain positions.
Indeed after choosing the layout one may postpone the raw
choice within its fibre until after these three steps.
No use of the raw choice enters B. Given the final answers
the successive kernels producing B have no dependence on
the remaining H. Those final answers are independent of
H by §2. Thus for any supported b the joint mass of b,h′
equals the mass of b times the right side of (1). This
proves (1) with a single conditioning convention.

#### Which row data may use the raw table and the secret

Here is the extra premise on the rows in this argument. It
matters when applying §6.2 to **other** instances of the Lean
statements. The [upper row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskUpperWitness.lean#L46-L60)
and [owner row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskOwnerWitness.lean#L159-L173)
congruences compare two ordinary tables at one fixed choice
of row parameters. In [`law_wfull`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskOwnerWitness.lean#L201-L208)
the parameters themselves can vary with ρ and sk. For example
the type of `zeros` permits a different set of witnesses for
each ρ. No congruence there identifies those sets.

For example, consider just the row structures, without
the first-pass hypotheses. Take the top row enabled
everywhere with constant e. At each address take the
whole zero set or the empty set according to a bit of ρ
or sk. Disable the two other upper rows and make every
owner exit successfully. These choices satisfy the
within-row congruences. They put either all 412 top
addresses or none into the mask, with all other fields
empty, so the bit alone can change usability.

Use [`Seed D = SecretKey × (D → Ans)`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Alias29ColumnReseed.lean#L14-L19).
Take `L sk = layoutDeep D` for every sk. Write `K=(ρ,(sk,x))`.
Let B₀ denote the part of B used to evaluate the four rows,
before adjoining their outputs. The two maps needed are

```text
rec  : RawTable × Seed D → B₀
keep : B → B₀.
```

B₀ records the final chain replies, the HT3 atom, all upper
atoms of §3.3 and the normalized owner success bits, including
those off the active branch. A success atom identifies the
completed local projection at its input e. Every singleton
records the entire relevant block. One can retain the
enablements, inputs and path carries as redundant data.
B₀ has no slots for seed positions, secret halves, the mask,
its usability or the outcomes of real signs. The larger B
also has independent coordinates such as the tape, so a map
from K is needed only for B₀.

**Fix the exposed record first.** On the full draw Ω let
B(ω) be exactly the tuple in steps 1–3. The law for
[RowsPremise](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImages2752.lean#L55-L74)
is the pushforward by `ω ↦ (K(ω), B(ω))`. The map keep
projects B onto the listed row data. Use D = D⁺ here,
before marginalizing the extra cells in (4), as in
[Machine reader §2.2](Uniform2754WorkerThreeMachineReader.md#22-first-passes-and-the-source-law).
This gives `joint_fst` at the enlarged domain. Equation (1)
is for this **same** B.

The record type and joint law in the interface alone do
not impose this choice. With the whole key as both records,
two identity maps and the diagonal coupling, one could
evaluate the rows directly from the key. This would give
the formal row equalities while disclosing the secret.
Such a record cannot replace B in (1).

Require the following two identities.

1. For **every** ordinary argument y the four row decisions
   depend on ρ and sk only through `rec (ρ,(sk,y))`.
   Concretely, there are fixed predicates `bt,bs,bb,bo` of
   a record and the appropriate address such that, writing
   `r = rec (ρ,(sk,y))`,

   ```text
   (Ut ρ sk).W t y ↔ bt r t       (Us ρ sk).W s y ↔ bs r s
   (Ub ρ sk).W a y ↔ bb r a       (Uo ρ sk).W p y ↔ bo r p.
   ```

   W* gives these equivalences for every ρ, sk and y,
   as required by the four `rec_` fields. At equal records
   the evaluated decisions agree. There is no need to identify
   the functions at unrelated replacement tables.
2. On each supported joint draw, the coordinates of the
   actual source table used in these evaluations give the
   recorded data. In symbols, `rec K = keep B`. Here x is
   the restriction to D of the source answer function, with
   the normalization and placeholders of §5.2. If that
   function is called H, the coordinate identity is
   `x d = H d.val` for every `d : D`. In this note H in
   (1) denotes the hidden variables instead. The identification
   with the record is **after extraction**. Neither x on the
   entire fixed set nor the raw installed words need be given
   by B.

For clarity, these are the choices and proofs of the two
identities for W*.

* Use a common E of the §3.1 inputs with a fixed default
  for a disabled address. Use one `zeros a` at each address,
  ranging over **all** the witnesses of §3.2 at each e,
  including all raw tables and secrets. Keep no test of
  which key supplied such a witness. On an enlarged block
  pull the set back along restriction to the paper block.
  To compute `enabled,e` at y, install the coefficients
  using ρ and sk, invert the chains as in §2 and determine
  the HT3 atom. Read the success paths down to the parent
  of the address, using precisely the higher atoms.
  In particular these two outputs are functions of the
  indicated records at every y.
* This construction also satisfies the higher-set
  requirements at **fixed** ρ,sk. Use
  [`G2752`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskClasses.lean#L145-L156), which includes
  the coefficient and chain classes, the HT3 tree and the
  public-key calls. For
  [`layoutDeep D`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskOwnerWitness.lean#L142-L146)
  the precise `fixed_G` statement is

  ```text
  ∀ d : D, d.val ∈ G2752 → d ∈ (layoutDeep D).fixed.
  ```

  Apply [`layoutWith_fixed_G`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskOwnerWitness.lean#L92-L94)
  with [`classes2752`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskClasses.lean#L248-L251),
  `deepAt` and `deep_classes_none`. In fact
  [the fixed component](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskOwnerWitness.lean#L80-L83)
  is definitionally this set. Thus agreement there gives
  the same installed inputs and recovered final replies
  at this fixed ρ,sk. Agreement also on the indicated
  [higher blocks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskUpperWitness.lean#L91-L106) gives
  the same choices at the next row by induction. At the
  owner use [`upperHiLeaf`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskOwnerWitness.lean#L148-L157).
  This proves `enabled_hi,e_hi,t_hi` under the packet
  inclusions of §4.2.
* To get `bt,bs,bb`, return false at a disabled address
  or a success cylinder. A completed zero on an extension
  of its success record is excluded by §3.2. On an enabled
  singleton use membership of the recorded pair of e and
  block in the common zero set. Thus even though the
  expression for `W` reads a full block, changing omitted
  cells within a success cylinder cannot change the bit.
* For owners use common T,N and `exitOne`. T contains the
  address, fixed parameters and recovered carry, taking
  the default of §3.3 when needed. For N take the restriction
  of the normalized ordinary argument to the owner block,
  so `nb_F` follows by inclusion. One may use the disjoint
  union of the block types tagged by p. Use the same
  isolated zero-base routine of §4.1 on these inputs for
  every ρ,sk. The predicate `bo` negates the recorded
  finite-success bit. Equality of that bit suffices even
  when active records leave some of N free.
* Define `rec` by these deterministic extractions on the
  product key, using the normalized success computation
  for each owner. To see the second identity on the joint
  draw, read the prescribed chain replies in increasing
  column order and increasing step order within a column,
  including each last reply at its actual address as in
  §2. Thus the extracted endpoints are the given
  ones. The HT3 block agrees on the domain of its record
  or everywhere on a singleton. Disjointness in §3.3
  recovers that atom. Induct through the other upper rows
  in order, first recovering e and then the unique atom
  from the corresponding coordinates. The normalized
  owner blocks at the recovered carries yield exactly the
  prepared status bits by the active and inactive record
  laws of step 2. This gives `rec K = keep B` without
  conditioning on a hidden address. The same extraction
  after the free move gives the same record by §5.2.

Finally use the [three field identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskUpperWitness.lean#L112-L141)
and [`mem_leafField`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752MaskOwnerWitness.lean#L181-L199).
At record r the top, suffix and branch memberships are
`bt r, bs r, bb r`. Leaf membership at p is

```text
¬ bb r p.2 ∧ ¬ bs r p.2.2 ∧ ¬ bt r p.2.2.2 ∧ bo r p.
```

By extensionality of each finite set this determines
[`mask`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752FailureMask.lean#L134-L146). Applying
[`usable`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/MomentKeyMass.lean#L14-L22) just tests four
cardinalities. Write F for this reconstruction from r.
Then on the support of Ω,

    f*(K(ω)) = F(keep(B(ω))),   U(K(ω)) = usable(F(keep(B(ω)))).

In particular for all supported ω, ω′ require

    B(ω) = B(ω′)  ⇒  f*(K(ω)) = f*(K(ω′)) ∧ (U(K(ω)) ↔ U(K(ω′))).

This holds even if ρ, sk and the installed addresses differ.
The two displayed identities prove the implication for W*.
They use only the fixed exposed record above. A formal
version can take that record and its law as parameters,
then prove the implication by the four membership tests.

With these premises both functions defined using [productFail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752MaskAverage.lean#L68-L82)

    f* = productFail L W* K,            U = usable f*

are 𝓑-measurable. So are activity at **each** p and
qualification in [the opening rule](Uniform2754WorkerThreeIssuedLeaves.md#31-which-suffixes-are-open)
as a function on **all supplied tickets**. Equivalently
the entire table of these decisions is measurable before
processing any ticket. Evaluating it on an adaptively
selected ticket may also use the observed prefix. A
realized prefix is not included in 𝓑. At a qualifying
ticket reveal only X_b and Z_(b+1),…,Z_T per column.
For 0 < b < T this gives no full word Z_b. With (1)
the complete-fibre argument of
[the live input estimate](Uniform2754WorkerThreeIssuedLeaves.md#33-mean-of-the-input-count) now
applies, even after earlier observer hits.

The inclusion of lower labels in 𝓑 is **for the upper
estimate only**. In the lower estimates instead fix the
upper preparations by index, varying the particular hidden
lower label or seed being tested. The higher predicates,
carry and paths use no such variable. For a varying selected
middle label the record still fixes the owner word and
activity by [the active equivalence](Uniform2754WorkerThreePhysicalMenu.md#32-exactly-the-blocks-of-this-record).
Upper grants on a common prefix are unchanged, and the
service still uses background on the seed forms. This
gives [the lower invariance](Uniform2754WorkerThreeDeepRead.md#41-the-input-observer) with the
same restriction on what the channel can read.

### 5.2 The source key and the permutation

First assemble x as in the joint construction. Conditional
on ρ,sk, §§2–3 restore the product law on the ordinary
upper addresses. The deep placements, statuses and owner
records average to independent uniform blocks at fixed
higher inputs. The change of base permutes each owner
block for a fixed deep bank. Include independent originals
at overwritten coefficient positions, the additional
indexed words at the given high seed, the salt placeholders
and the message placeholders. Summing out D⁺ outside D
therefore gives exactly

    Pr[K = (r,k,y)] = nu(r) · |SecretKey|^−1 · M^(−|D|).          (4)

For the reader quote condition on K and draw the auxiliary
data by their conditional law. The fresh starts, options
and service tape are still drawn afterwards. The option
law and the independent fibre draw use just the given
decoder. These are the [two averages](Uniform2754WorkerThreeIssuedLeaves.md#6-the-credits-and-the-two-averages).
Neither (1) nor the next permutation is asserted conditional
on K.

For the free move let P be B **without** the service tape,
augmented by H, ρ, sk and the physical placements computed
from them and the lower preparations. Include the realized
message and salt data, using the uniform physical answers
recovered from the fibre and option data. Keep out all old
free answers, any complete table containing them and the
realized history. Write N(P) for the disjoint union of

* the unprescribed chain cells of §2,
* the complements of the successful records and the
  unprescribed key cells of §3,
* the physical deep and owner free cells of
  [Deep read §2.3](Uniform2754WorkerThreeDeepRead.md#23-return-to-the-physical-bank).

Conditional on P, the words w on N(P) and the q-word tape d
have independent uniform law. For the upper part this is
the inverse of §2 and the product of atoms in §3.3, with
the key drawn in order. For the lower part use the true
conditional record laws of step 2 above. No later draw
selects on w. The argument includes unusable keys.

The invariant for the service is that no sign or verifier
step reads N(P) **privately**. A selected tree uses only
dom r inside its own block. Each singleton or frozen block
is entirely outside N(P). The key calls and every revealed
chain word are prescribed. For the lower part use the prescribed bank and
[owner data](Uniform2754WorkerThreeDeepRead.md#23-return-to-the-physical-bank), with the
[payload rule](Uniform2754WorkerThreeDeepRead.md#51-a-rule-on-every-history) even on histories
without an actual issue. A verifier query goes through the
public channel, including on a repeat. Neither private
calculation fills the public cache. This is an invariant
of the service, with no simulation of an arbitrary failed
physical signing run. The later test of `All` takes
place outside it.

Define jₛ(P,d_{<s}) to be the address of a first public
read in N(P) at tape step s of the original service, or
⊥ otherwise. Set it to ⊥ on an unusable key, at every
[initial padding read](Uniform2754WorkerThreeJointLoss.md#32-a-prefix-of-the-pricing-tree), on a private
use, repeat, sign, missing step or other action. Include
verifier reads. The channel never uses w, the observer or
a future word. Its query and public cache at s use only
the strict prefix. Therefore jₛ has the stated arguments.
Its nonempty values are distinct.

Define Φ_P(w,d) = (w′,d′) by simultaneous assignments

    w′(q) = d(s)      if jₛ = q,       w(q) otherwise,
    d′(s) = w(jₛ)     if jₛ ≠ ⊥,       d(s) otherwise.

Recover d in increasing s. Its recovered prefix determines
jₛ. Read w′(jₛ) in the nonempty case and d′(s) in the
empty case. Recover the old w at the exchanged addresses
from d′ and elsewhere from w′. This inverse proves the
conditional uniform law after the move. The original tape
still supplies the serviced log. The second component of
Φ_P is only for the change of variables.

The physical destination uses w′. To evaluate the mask
there, use the same normalized source convention as for
x, writing x′ for the table with the free changes carried
back to those coordinates. Keep the same placeholders.
Then, **pointwise**, for K′ = (ρ,sk,x′),

    productFail L W* K′ = productFail L W* K.                     (5)

Indeed the chain inverse recovers the same Z at every
step. Induct down the tree rows. Each successful cylinder
still matches and has no zero witness. Each remaining
block is unchanged. The key prescriptions and all path
carries persist. The deep prescriptions give the same
bank, so normalization uses the same permutation. Every
active owner retains its record and status by
[the exact record test](Uniform2754WorkerThreePhysicalMenu.md#32-exactly-the-blocks-of-this-record). Every
inactive owner retains all possible inputs to its isolated
test by [the inactive case](Uniform2754WorkerThreePhysicalMenu.md#34-an-inactive-record).
This proves (5) at **every** address, including those
never used. It also proves preservation of the key,
argument token, activities and words D(a). By §4.2 all
actual successes and completed misses on the destination
satisfy the required comparisons.

Summing over P recovers the installed destination law
including the player tape. In this calculation physical
salts and messages have the original law by
[the two placements and decoding](Uniform2754WorkerThreeDeepRead.md#21-the-independent-sources).
The event `All` is tested there, after the move.

### 5.3 Projection at an owner

The inverses and partition in §§2–4 reconstruct all higher
data from the installed upper destination and ρ,sk.
Changing only the genuine quarter replies Vₚ in
[the projection](Uniform2754WorkerThreeLaunchPrice.md#32-data-that-may-be-used-for-a-projection) at fixed deep
bank changes none of them. The projection needs no extra
fixed service data. Thus it preserves the nonce law used
there. On a common prefix before an issue at p, all
previous tickets are at other owners with unchanged
records and cuts. There is no advance HT0 opening at p.
Apply [the prefix argument](Uniform2754WorkerThreeIssuedLeaves.md#34-the-comparison-before-a-first-inactive-issue),
including at a sign before a later failed sign. This
checks the required input events without fixing d, the
realized mask or the outcomes of output tests across the
two projected realizations.

## 6. Which bounds and prices carry over

### 6.1 All four local rows

Fix ρ,sk,i,x, including x of no interest to a successful
sign. Replace J(i) by v. The earlier records, enablement,
all triples and the incoming carry for this call are fixed
before v. Use zero carry on a disabled row. If enabled
the remainder lies below [newCT](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752ScreenCensus.lean#L24-L41).
This is exactly the fixed-input property needed for
[the split](Uniform2754WorkerThreeLocalRows.md#1-split-off-a-single-draw-table). The chosen carry need
not equal an earlier default at an unreached place.

Use the first-pass machine hypotheses stated at the start
of [Four local failure bounds](Uniform2754WorkerThreeLocalRows.md). For the
[FirstPass fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752MaskRows.lean#L43-L70) take `sp` to
separate all 2^256 ordered judge packets. On the nondraw
component use the same [short event](Uniform2754WorkerThreeLocalRows.md#2-a-finite-construction-on-p)
and, off it, the same embedding of the first u pairs.
Use `unitPolicy` with the fixed carry.

By (3) membership after replacement at an upper i gives
a completed zero on **that v**, with the same inputs to
the first pass. In particular no extension can choose
different draw answers. A disabled row has no such
membership. At a leaf membership gives the failed isolated
bit on v with the specified tₚ. Thus off `short`,
[the first-pass implication](Uniform2754WorkerThreeLocalRows.md#5-the-row-and-its-cover) forces
`exhausted` with u offers and 14 refusals in every case.
For an infinite owner run use the contrapositive explicitly.
Off `short` and off `stops`, [the finite prefix proof](Uniform2754WorkerThreeLocalRows.md#4-supply-the-offers-without-entering-the-second-pass)
supplies every request through acceptance in finite time,
with no full handler or duplicate veto. The
[comparison with exhausted](Uniform2754WorkerThreeLocalRows.md#5-the-row-and-its-cover) includes
acceptance on the last offer. Hence there is a finite
first exit at one, contradicting §4.1. Thus off `short`
even nontermination implies `stops`. This supplies `first`.

The `loss` calculation is independent of which
completions count. There is one row per i,x, with no
factor for the number of witnesses.

| Judge layer | Same loss bound | Same lower margin in the share, in 10⁻¹⁸ |
|---|---:|---:|
| 0 | 39/2³⁶ + 2⁻⁸⁰ | 76962290 |
| 1 | 2⁻³³ + 2⁻⁸⁶ | 5282258 |
| 2 | 2⁻³⁸ + 2⁻⁸⁶ | 206793 |
| 3 | 2⁻⁴⁴ + 2⁻⁸⁶ | 799 |

Hence we have the inputs of
[FirstPasses.bounds and law_rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/Uniform2752MaskRows.lean#L113-L139)
at each supported ρ. This gives
`Laws (avgKeys nu (original D)) (productFail L W*)`.
The seven orders and denominators of
[the installed law](Uniform2754WorkerThreeMaskCosts.md#6-averaging-over-installed-coefficients) and
[Pr[¬U] ≤ 2^−160](https://github.com/bramcohen/shrincsplus-ring-golf/blob/89fd87e75a483895bf2e04786e8222ccca884d28/src/MomentKeyMass.lean#L73-L88) are unchanged.

### 6.2 Prices

Use W* throughout, including in the smaller key and in
the disintegration for the full key. The live-input bound
requires both record identities of §5.1 in addition to
the within-row congruences. The smaller key need only
retain the upper records and status bits to fix the mask.
In particular no assessment of whether **this** draw
actually signs successfully may enter the decoder.

* At a given K the four sets can change from those of
  [the earlier witnesses](Uniform2754WorkerThreeJointLoss.md#21-the-domain-and-the-indexed-coefficients). So can the
  chosen carry, physical bit at a previously unreached
  owner, activity, strong and usable flags, surviving mass,
  decoder, conditional coins and reader prices. Recompute
  them. For instance on a usable key the acceptance
  probability is now A(5713) M(f*)/(29·2826625351680)
  in [the mass notation](Uniform2754WorkerThreeMaskCosts.md#2-a-single-decoder-and-two-disjoint-ranges). There is
  no transfer by equality of the old and new games.
* The point 5713, strong and usable thresholds, mass
  **bounds**, rate rows and allowable schedules stay fixed.
  [The comparison argument](Uniform2754WorkerThreeMaskCosts.md#31-an-amount-for-which-this-is-a-theorem) applies
  to the reader for this mask and these coins. Apply
  [the weak and short prices](Uniform2754WorkerThreeMaskCosts.md#4-supplying-the-literal-weak-and-short-bills) on their
  new branches. Those bounds were uniform in the mask
  subject to their stated guards. The weak maximum must
  be taken on the new support.
* For [the live-input estimate](Uniform2754WorkerThreeIssuedLeaves.md#33-mean-of-the-input-count) fix B
  and run the channel without consulting hits. A hidden
  Z(c,s) with 0 < s < T has never been opened. Varying it
  alone leaves the prefix unchanged. Every earlier test
  while hidden used the tape regardless of the candidate,
  and the §3 records, tickets on that prefix and cache are
  unchanged. By (2) a fixed candidate costs at most
  ceil(2^64/131)/2^185. At s = 0 the §3 record supplies
  just one screened D(a) per opened leaf, also on repeats.
  The [screen](Uniform2754WorkerThreeUpperInputs.md#52-the-screen-and-count) allows at most
  two cuts b(c) = T[c]−D(a)[c] equal to zero per leaf.
  Thus at most 2g distinct starts in the group have been
  opened. Replacing the polynomial by any one agreeing
  there preserves the prefix by the same induction. Each
  nonempty class of prior openings is the entire evaluation
  fibre, so a hidden start costs 1/F by (1). Summing at
  first reads gives E A ≤ E H in that note, with rows
  9 and 10 respectively.
* For [the step forcing an issue](Uniform2754WorkerThreeIssuedLeaves.md#51-a-chain-implication-at-every-submitted-step) use the
  ordered triple fixed in §3. With A = 0 and no output
  mark, a submitted step giving its prescribed next label
  must have used the prescribed packet with its live input
  already available at first public read. For plain length
  P and m₀ = ceil(P/2), coverage of slot m₀+2 forces a
  reverse-index-zero step in columns P+6 through P+8.
  Its output is one of that triple once the submitted tip
  is identified. This forces an earlier opening, hence a
  processed active issue on the synchronized path. Only
  **then** use its D(a) and the §3 links to descend.
* Under the other premises of
  [the signed comparison](Uniform2754WorkerThreeJointLoss.md#1-statement) and
  [the issued-leaf bound](Uniform2754WorkerThreeIssuedLeaves.md#1-bound), (1)–(5)
  now supply the upper sampling and preservation steps.
  Use the new ε = Pr[¬U] everywhere. The same estimate
  E gap ≤ max(0,6(q−t)·2^−256 − bₜ) gives zero for
  t = 4 at q ≥ 4, t = 1 otherwise. The zero counter
  and literal top with 2^−132 are unchanged.

This does not construct an [EnvironmentP witness](Uniform2754WorkerThreeMaskCosts.md#5-what-a-literal-environment-costs),
prove the separate Cells split estimate or certify
numerical receipts. It does not formalize the local image
premises in Lean.

## 7. Reproduction

From `docs/reduction` run the
[finite checks](scripts/Uniform2754WorkerThreeUpperLaw.py)
with Python 3.11 or later and assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeUpperLaw.py
```

Check the group sizes, packet fields, coefficient room,
projection counts and row interfaces at `89fd87e7`. In
a two-column example invert 32,805 tables, with unequal
raw fibre sizes. A separate example uses two success
cylinders, including a duplicate witness, and a zero
test depending on a spare bit outside their union.
Partition 65,536 tables into 32,144 atoms. Check the
size of each, fixed-set constancy on sibling changes
and the owner activity and status distinction.

Check the record interfaces at `d40d4c17`. In a four-row
binary example two placement bits select a final answer
among four fixed coordinates. Vary both bits, all four
fixed answers and the twelve block bits. The 262,144
draws give 1,376 record fibres. In each fibre all four
placement pairs have equal counts, the fixed answers can
vary and the mask is constant. Omitting the owner bit or
letting a row test either placement bit separately breaks
constancy in this example. Finally invert 4,096 free-word
moves with an adaptive choice,
cache repeat and optional stop. These small examples
test the probability argument. They do not model the
tree search or the offer order.
