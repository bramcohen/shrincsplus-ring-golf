# Which failure law applies at 2,752 bytes?

**Use the original seven moment bounds with a new mask.** At
[27432a7b](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752FinalPTopsFixed.lean#L9-L17)
the seven fixed specializations use the 2,754-byte test. For the
installed 2,752-byte signer take the general theorems with the mask
of §2. Section 3 gives its `keep` proof. Sections 4–5 reduce its
`Laws` proof to four local bounds on the actual returns. The reduction
is on paper. The local bounds still require the indicated links to
the search and shortage estimates.

## 1. What changes

[law_fixed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752FinalPLawFixed.lean#L64-L75)
uses an opponent at [length 2754](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2754ImagesKeptBytes.lean#L10).
The [new length](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Verification2752.lean#L10) is 2752. Even on
a common table, [fixedFailures](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2754FinalFixed21.lean#L76-L81)
uses [selected exactCut](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29ColumnFamilyCut.lean#L19-L42).
[exactCut](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29ColumnFamilyExactCut.lean#L19-L24)
tests `fullUP` with `accU (skipOK …)`. Both its
[decoder](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29JointWord.lean#L77-L87) and its tree matter.
The abstract `Laws` type in [PSupply](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752FinalPSupply.lean#L6-L10)
does not identify those tests with a new implementation.

Number the rows by the **judge** layer ℓ. Use
[judgeAll ℓ t](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752Judge.lean#L122-L152)
with the incoming carry t. Write N for the word count and C for
the carry modulus. An offer hits if the low 144 bits x satisfy
x < 128070 · C · N and ⌊x/N⌋ mod C = t. On a hit, unrank x mod N,
then use [Screened](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752ScreenCensus.lean#L54-L60)
to accept or count a refusal. The refusal limit remains 14.

| ℓ | Search | Sum, old → new | C, old → new | Offers, old → new |
|---|---|---|---|---|
| 0 | Owner | 435 | 54398 | 722181 |
| 1 | HT0 | 396 | 55563 | 898520 |
| 2 | HT1 | 435 → 434 | 54398 → 55713 | 1064219 → 1090041 |
| 3 | HT2 | 396 → 397 | 55563 → 55304 | 1328199 |

Use [the four new census rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752ScreenCensus.lean#L24-L37)
including the screened counts and N. The first digit of row 3
has width 42. For an explicit difference take ℓ = 2, t = 0 and
x = 3125430406857011707020086152918290, the new N. It is below both
cutoffs and below the [old N](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29JointWord.lean#L13-L15).
The old carry is 0 and the new carry is 1. Exactly one of accept
and refusal holds in the old test. Neither holds in the new test.
This separates the judges without making any assertion about the
marginal probability of a whole tree failing.

Use the actual [heap rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/generators/ht3_image_2752.py#L440-L455)
and [owner profile](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/generators/owner_image_2752.py#L19-L30).
Replacing the root count alone misses the
[child widths](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752SignerShapes.lean#L83-L92).
[signerTree_offers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752SignerTree.lean#L133-L145)
checks the three root counts. The owner profile starts at 9667
below the root, while the [old table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29Cycles.lean#L8-L11)
starts at 6839.

## 2. A particular mask g

Fix [the raw coefficient table ρ](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752MachineTransfer.lean#L129-L140).
Take a common domain D containing every one-block query and the
other queries of the experiment. Start with
[original D](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29ColumnReseed.lean#L15-L19), a uniform
secret sk and uniform table x. Install ρ at the indicated coefficient
requests for sk. Keep sk, ρ, the HT group and chain data and the
HT3 computation fixed in the following extension tests. In particular
the selected top, when present, stays fixed. Use the actual path
carry from the opposite tip, reduced modulo C. The HT3 key search
itself is outside the four rows.

Use the [same tuple types](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/RootFitsLayout.lean#L8-L14)
with digits (a,b,c,d) in ranges (512,992,512,412). Define the
following blocks of ordinary hash answers. Include **all** possible
operands for the indicated addresses, even on paths never examined.

| Field | Address | Tree number | Block |
|---|---|---:|---|
| top | d | d | HT2 tips, joins and layer-3 draws |
| suffix | (c,d) | c + 512d | HT1 tips, joins and layer-2 draws |
| branch | (b,c,d) | b + 1024(c + 512d) | HT0 tips, joins and layer-1 draws |
| leaf | (a,b,c,d) | p = a + 512(b + 1024(c + 512d)) | [Bₚ](Uniform2754WorkerThreePhysicalMenu.md#21-the-addresses), including owner joins and layer-0 draws |

For each of the **three upper rows**, put an address in its field
iff some successful sign has a **completed zero** at that call,
allowing every extension on the other blocks of that row, all lower
blocks, the message and scan inputs. Hold all higher blocks and the
address's own block fixed. Use only genuine executions on extensions
of the installed table. Recompute the scan and its history in each
execution. Include earlier paid visits to a failed
address in the same sign. Only the return of the entire search
counts. A callback zero can merely continue the search. A propagated
4 stops the sign and supplies no such witness.

For the **leaf** use the physical bit of
[Changing the base §4](Uniform2754WorkerThreeRebase.md#4-the-physical-search-in-normalized-coordinates)
with [the enlarged block](Uniform2754WorkerThreePhysicalMenu.md#22-conditioning-on-the-physical-statuses).
At the fixed higher data choose the incoming tₚ from any reached
owner launch in a successful sign over all completions of the owner
blocks and scan data, or zero if none exists. Let U contain the
tuples clear of the three upper sets. Set

    leaf = { (a,b,c,d) ∈ U | sₚ = 0 }.

Here sₚ tests a finite return of one by the isolated physical
routine at height 4 + [b ≥ 960] + [d ≥ 312]. It includes both passes,
the full menu and the duplicate veto. An infinite computation
also has bit zero. This last convention must be covered in §4.
The zero-base change is a permutation of the owner words at p
with the deeper rows fixed. Equivalently evaluate the physical
routine on the original words and the real base.

**Compatibility.** A completed upper zero supplies its own witness.
Compare any two reached calls with the fixed data above, including
an actual one and a putative witness of zero. The higher choices
and their path to the common leaf give the same carry, starting
from HT3. At this address the initialized lists, tips, joins,
ordered offers and both counters agree through return by
[the replay induction](Uniform2754WorkerThreeSignerVisit.md#61-two-occurrences-of-an-address).
The marked leaf below this address changes the marks saved for
later, without changing the selection. Thus a completed one excludes
any zero witness. Every reached owner has three higher ones and
lies in U. Its carry is common by the same induction, and
[physical replay](Uniform2754WorkerThreeRebase.md#42-compatible-physical-bits)
identifies its bit for both possible completed results. These are
the four required [mask implications](Uniform2754WorkerThreeIssueLog.md#4-a-compatible-failure-mask).

## 3. Placement and keep

For a fixed address take J to be its whole block and take the
[placement](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29ColumnExchange.lean#L11-L26)
to be inclusion in D. This embedding is constant under replacement.
The coefficient installation leaves the block unchanged. The
large index type is harmless here. It avoids choosing a set of
addresses from the responses read on that very set.

For an HT row with judge layer ℓ, the
[tip and join headers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/generators/ht3_image_2752.py#L517-L542)
have low 16 bits (ℓ−1) · 4096 plus 256, 2304 or 512. The 2304
case is the [second tip call](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/generators/ht3_image_2752.py#L563-L597).
Word one is the [tree number](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/generators/ht3_image_2752.py#L906-L926)
put back by [the ports](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/generators/ht3_image_2752.py#L554-L561).
For the [judge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/generators/sign_image_2752.py#L304-L324) the low
twelve bits are 4 + 256ℓ. The rest of word zero and word one
give the leaf and parent tree. Together they recover the indicated
tree number by radix 1024 at ℓ = 1 and 512 otherwise. The 992
choices of b leave a gap in that radix. The owner blocks are
disjoint by [their packet fields](Uniform2754WorkerThreePhysicalMenu.md#21-the-addresses).
All these rows miss the installed coefficient requests with low
byte 1. They also miss the fixed chain and HT3 computation. In particular even the final
[key calls](Uniform2754WorkerThreeStatus.md#23-the-public-key-and-carry-are-fixed-before-the-menu)
with low twelve bits 512 or 2560 have layer nibble 3.

For another address in the same row, its upper zero test already
ranges over every value of the replaced block. Its truth value is
therefore unchanged. At the leaf, U and tₚ are chosen before the
owner blocks, and only the bit in the replaced block can change.
This proves `keep` in both directions. No preservation across
different rows is needed. A test limited to addresses reached in
one fixed scan would lack this argument.

## 4. The local bounds still needed

For each ρ, sk, row ℓ, address i and old table x, let v range
uniformly over J → Ans. Let B(x,v) mean that i belongs to the field
of g after replacing its block by v. The required local estimate is

    Prᵥ[B(x,v)] ≤ Pℓ.                                             (1)

Here are concrete inputs sufficient for (1).

* Give a [FreshRetry.Row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/FreshRetryRows.lean#L18-L47)
  on J → Ans at ℓ. Split the words into a prefix and a uniform
  table. The prefix may determine the injective list of offer
  addresses and the policy. For example, generate the two child
  lists from non-draw words, enumerate the offers along the
  continuing path, and complete unused slots by distinct unused
  draw cells. Prove agreement through the first decisive answer on
  the good event. Initialization may read outside the list.
* Prove `B(x,v) → row.short v ∨ row.stops v` for every v. This is
  the new `fail` field. The [old field](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29ColumnTreeKeys.lean#L54-L62)
  uses [rootFail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29RootMiss.lean#L29-L33)
  at the old `tr`, check and parsed block. The new covering event
  must include shortages, a veto after a hit and any failure of the
  fresh-offer description. For eligible owner blocks it must cover
  the entire zero bit, even on never-visited inputs. Exhaustion uses
  the new judge and 14 refusals. Plain failure to find an accepting
  answer omits a [duplicate miss](Uniform2754WorkerThreeSelection.md#5-selecting-at-the-root).
* Prove `pr row.short ≤ loss ℓ`. For the owner, the priced shapes
  have [goodn_fits_shape](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752PricedCountAll.lean#L237-L247).
  With [OwnerLink2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752OwnerRow2.lean#L52-L62)
  apply [ownerRow2_fails_le_gen](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752OwnerRowGen.lean#L40-L58).
  The return implications for [16](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752OwnerRowPriced.lean#L118-L123),
  [32](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752OwnerRowPricedWide.lean#L83-L89)
  and [64](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752OwnerRowPricedWide.lean#L128-L134)
  require the link, the actual parsed oracle and the corresponding
  `fullUP = none`. For the three HT rows one can use
  [Cover.loss_le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752JoinTails.lean#L142-L162)
  after supplying a cover such as [Trees.cover](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752TreeSupply.lean#L155-L167)
  with its site data and residual probability bound.

[Row.le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/FreshRetryRows.lean#L43-L60) now gives (1) at
Pℓ = [share ℓ](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752CarryTable.lean#L61).
The shortage and scan events need no independence from each other.
Use one covering event for all
zero witnesses at i, since their initialized local traces agree. A separate average for each possible witness
does not bound their union.

## 5. From local rows to all seven moments

Write bℓ for [the exponents](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2753ScreenRates.lean#L47-L52)
and dℓ = 2^bℓ − 1. The share is uℓ/(10000 · 2^bℓ).
The last column is extra room in its numerator, if required for a
separate error bound **under the same local law** in (1).

| Field | bℓ | Orders | uℓ | Extra |
|---|---:|---|---:|---:|
| leaf | 19 | 110 | 9039 | 961 |
| branch | 23 | 58, 121 | 8241 | 1759 |
| suffix | 28 | 3, 13 | 8614 | 1386 |
| top | 34 | 1, 6 | 6735 | 3265 |

Even with the whole extra column, Pℓ · dℓ ≤ 1. Use the enlarged
Pℓ in (1) if the extra is spent. The [Installed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752Profile.lean#L17-L32)
fields can now be given literally. Take Ω = J → Ans and ι empty.
The parser sends v to (v, the unique empty function). For each x
take `Search.failed (v,_) = B(x,v)`, with bound (1) by the parser
bijection. Its `fail` is immediate. Equivalently at the unmodified
share take `row.fails` as `Search.failed` and use the implication
of §4 as `fail`. Use the placement and `keep` of §3 in both cases.

Form [Profile.forest](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752Profile.lean#L53-L62)
and apply [joint_leaf, joint_branch, joint_suffix and joint_top](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Uniform2752Forest.lean#L46-L81)
with keys = original D, lower k = pure k and fail = g for this ρ.
The prior and support equalities follow as in `law_fixed`. This
gives [Joint](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/MomentKeyTail.lean#L13-L15) at the displayed orders.
Indeed, for a set S excluding i, refreshing i preserves the table
law. By `keep`, simultaneous failure of S after refresh implies
failure of S before refresh. Apply (1) for i at each old x and
[induct on the set](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/Alias29ColumnJointKeys.lean#L31-L66).

Finally average each fixed-set inequality over the actual law of ρ.
The installed draw chooses ρ independently of sk and x. The result
also holds on any compressed key preserving the joint mask, by
equality of event probabilities. In particular keep the higher
data and physical bits of §2. There is no need to identify the
installed raw coefficients with uniform words. The
[strong and usable limits](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/MomentKeyMass.lean#L12-L22)
stay (614407,82,2,0) and (614407,145,12,5). Neither the general
top's other inputs nor (1) follow from this arithmetic.

## Reproduction

Run `python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeFailureScope.py`
with the pinned revision available in Git. The [check](scripts/Uniform2754WorkerThreeFailureScope.py)
reads the image constants, counts words by digit sums, checks the
carry example and checks the seven numerical implications. It does
not execute a signer or certify a local search bound.
