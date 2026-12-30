# Reader inputs at 2,752 bytes — referee report

Reviewed against `33de913e3b`. PASS means a mathematical witness or implication
under the stated local hypotheses, with any needed details given below.
FAIL identifies an absent identification or a missing condition in the
cited argument. No result here certifies a Lean build, completeness, the
global placement identity, or the existence of the required joint law.

## Domain and source rows

| Input | Verdict | Reason |
|---|---|---|
| `Dm,hDm` for the original reader | PASS | Include the original run domain explicitly. |
| `D,domain` for the log reader | PASS | Include the run domain of the chosen log image. |
| `σ` | PASS | Take `seed128 sk`, the high half, hence `s` at `key a s`. |
| `sites` | PASS | Every indexed request has block index zero. |
| `ok` | PASS | Each machine domain is a summand of its own run domain. |
| `covers` | PASS | Use the lifted footprint in [ReaderTop §1](ReaderTop2752.md) for each submission. |
| `K,keyRec,κ,fact` | PASS | Unit, constant record and [fixedFactors](../../src/Uniform2752ReaderRecord.lean). |
| `Ut` | PASS | Uses fixed data alone. |
| `Us` | PASS | Adds one top block. |
| `Ub` | PASS | Adds one suffix block. |
| `Uo.T,N,t,nb,t_hi,nb_F` | PASS | Adds one branch block for the carry and reads the owner's block for the normalized input. |
| `Uo.exitOne` machine specification in [RowsLog §4.4](ReaderRowsLog2752.md) alone | FAIL | The leaf word for the offer is unspecified. The corrected initialization below gives PASS for the capped image. |

[Query](../../src/ShrincsGolf/Oracle.lean) has an unbounded natural block
index. There is no finite universal table domain. For the common sizes take
the union of [runDomain2752](../../src/Uniform2752RunDomain.lean),
[logDomain](../../src/Uniform2752ReaderLog.lean) and, for each further image
used, its machine domain. Adjoin for each submission and each secret the
footprint of `liftM (sub.everyMessageSucceeds sk) : OracleComp World Bool`
as in [retained_win](../../src/Uniform2752ReaderRetained.lean).
Retain the extra honest footprints from RowsLog and the finite service union
over coins, public keys and answer histories up to the fixed horizon.
These are finite unions of finite footprints or finite-depth trees with finite
branching. This handles even a query outside the one-block book. The
individual key and sign footprints in RowsLog alone need a separate
inclusion proof to substitute for the lifted footprint. No such substitution
is required. [request](../../src/Uniform2754ImagesAddress.lean) uses
`wirePrfHt`, so `Bank.included` proves sites for every seed.
Use the same image in the domain, failure test and retained experiment.

For [RowsLog §§2–4](ReaderRowsLog2752.md) the three end columns are
18–20 at even layers and 19–21 at odd layers, with last step 52 and 41
respectively. The exceptional width 42 at layer 3 column 0 is outside both
ranges. The moduli in [classify_chain](../../src/Uniform2752PacketClassifier.lean)
leave the tree, leaf and column unchanged by the bounds 2⁶⁴, 4096 and 32.
The source queries thus lie in `G2752`. To match the scheduler's `d0`,
evaluate its trace on zero replies. Zero coefficients give zero starts,
every successor is zero by `chainNodeOf`, and folded partners are zero too.
The extra slots and high bits therefore vanish, yielding exactly
[Address.words](../../src/ChainDigitCode.lean) at zero even for folded
columns. On a general source table the endpoint is the low 121 bits plus
2¹²¹ times word 2 reduced modulo 131.

Choose a fixed selector on successful partial records compatible with the
restricted table, returning none on the empty set. Congruence uses only
equality of selector arguments. Identification with a particular successful
call additionally needs common-request determinism. For the capped image
use the paired transitions in `bramcohen/w10-capped-rows`,
`docs/reduction/ReaderCappedRowsProof2752.md` §§1–2, including caller
return and initialized portions of memory. The HT3 search block is fixed.
At each next layer the previous tag and the newly included block agree by
function extensionality. This proves both `enabled_hi` and `e_hi` through
trees d, c+512d and b+1024(c+512d), including the none cases. The opposite
tip is divided by the layer carry count and the remainder stored at TARGET.
The counts in descending order are 55304, 55713, 55563, 54398.
After the branch restriction the same argument proves `t_hi`, including
fallback zero. For `nb_F` apply `leaf.own p j` pointwise below the fixed
sigma constructor. Extra deep cells in F cause no additional obligation.
These functions quantify over possible traces once and ignore the external
raw table and key arguments, as required by the four factor equalities.

**Owner correction.** For p=(a,b,c,d), set `mem64[4328] = a.val` as well
as `mem64[4320] = pos(p)`. [SignOwnerOfferHash](../../src/SignOwnerOfferHash.lean)
reads the former independently. Changing it to another digit with the same
packed position changes the decoded owner since the layer-zero address is
that digit plus 512 times the parent. The stipulated block oracle could
then return its outside default. Set bytes 5120 and 5121 to zero for the
canonical capture choices, as in the paired proof §2.4. Start with the
specified clean cache, zero endpoints, carry, zero PAD, valid caller link,
width, count banks and ROM. Fix unused initial data canonically. Quantify
over a finite first return with result one, using false on unequal owner
indices. This defines the required predicate without a termination premise.
The two capture selectors may vary in the physical comparison because their
stored captures are outside subsequent search reads.

## Physical gate

[PhysicalPlaces §§1–4](ReaderPhysicalPlaces2752.md) supplies these local
inputs to [ReaderGateP](../../src/ReaderPlace2752.lean) for a supported
record with distinct examined labels per site and degree.

| Input | Verdict | Witness |
|---|---|---|
| `hΔ` | PASS | Construct the *whole* Deep structure once per usable exterior. |
| `hk` | PASS | Set the secret field directly to `key a s`. |
| `Δ,allSites,Q,zavail,M,hid,R,U,bg,ho,hb` | PASS | Use the common data and defaults below. |
| `vs,fi,vo,un` | PASS | Selected-index representation, under the stated distinctness hypothesis. |
| `pl` | PASS | The first packed operand is the current chain node. |
| `rs` | PASS | Record cells use tags 0, 4 or shallow 231. |
| `us` | PASS | Upper cells use tags 0 or 4. |

Restrict the scheduler of `42b8a3901b`,
`src/Uniform2752ReaderPlaceLayers.lean`, to the book-containing domain.
Every classified source and destination has tag zero and block index zero.
The extension commutes with each swap since both endpoints are inside,
including coincident endpoints. A common dummy at indices beyond the
schedule has no effect. Increasing offsets of widths minus one enumerate
the steps uniquely. Zero-table evaluation gives common distinguished
addresses as above. For the general trace, hold the indexed coefficient
replies and each distinguished word fixed across columns. Group refresh
at multiples of 12 reconstructs the same coefficients. Induct on step,
column, leaf and tree. Before step k the earlier answers determine both
the current node and any earlier folded ends. Its class is k, so the
placed reply is the fixed word k. This gives the same true packet and
next node across keys, even though the coefficient request addresses
change. Ordered free complements require the reindexing in §1.

Use a common background including the replies used by the service at
candidate seed forms. Keep genuine exceptions in the placed table.
Use the history-based [service](ReaderServiceRule2752.md), common sign,
grant and availability functions, all deep sites, common lifts, the
quarter sites and their two ordered zeros, and the common normalized
record with its physical rebasing. Define `Δ.other` by the four families
and background after constructing them. Thus `ho,hb` hold by construction.
Choose identical defaults outside the used domains in every column.
Equality of just the label bank would be insufficient for `hΔ`.
The varying table T can be taken from `ofPlaced` for the local fields.
Identifying it with a separately sampled table requires §5.

Variable sources use the selected index on each side. A fixed half
source uses another examined index, hence its label belongs to that
side's exclusion set. Distinctness excludes the variable's value from
that set. A dummy has empty exclusions. Equality of matching operands
recovers the index on each side, hence the request by injectivity of
the pair map and the candidate by merging duplicates. Inactive blocks
have no middle candidates. These are precisely the four
[middle predicates](../../src/Uniform2752CoupledMiddle.lean).

For `pl`, restrict to classified q equal to the true packet. Both wire
formats put X first. Words 2 and 3 give its low 128 bits. The step fits
seven bits from bit 33 and the lower fields fit below it. Bit 40 is thus
the low mask bit, exactly X's high bit even when other mask bits are set.
The reconstruction is exact in 129 bits. For [Shape](../../src/Uniform2752CoupledDisj.lean)
tags 0 and 4 satisfy the middle disjunct. The only remaining case in R
has tag 231 with row at bit 64+26 equal to 0 or 1 by owner classification,
including malformed spare fields. This proves both shape predicates.

## Live counts and fees

| Input | Verdict | Scope |
|---|---|---|
| `hD0,hM,hA` | PASS | Each event indicator is bounded by its sum over suffix indices. |
| `hJ` | PASS | Equality for the exterior's own suffix snapshots. |
| `d0,m0,a0,z0,j0` | PASS | Nonnegative sums with zero extension. |
| `eD` | PASS | Given the deep product law and processed closure, including output closure. |
| `eM` | PASS | Given active menu replay and the conditional variable law. |
| `eA` | PASS | Given the upper marginal, suffix releases and fixed screened cuts. |
| `budget` | PASS | For the R6 observer domains and actual active fees, with nonnegative fee elsewhere. |

Use [LiveCounts §§1–5](ReaderLiveCounts2752.md) with N=Q−6.
At a usable exterior take Jx literally as J in
[the grid hypothesis](../../src/ReaderGrid2752.lean). It depends on
the common deep structure, tree, tape and initial assignment. On the
same pre-answer snapshots `First` is exactly an uncached Form ask.
The padding query has byte 255, so cannot be First. A bottom seed has
no miss. Thus counting seed kinds gives Jx, even with repeated padding.
Off usability set all counts and charges to zero.

For each index and selected location sum over the weighted preparation
before grid copying. Sum out free completions first. Partition by frozen
data so the chosen operand, availability and rate are constant. In each
class the hit mass is at most the selected mass times the conditional
atom bound. The [measure proof §5](ReaderMeasureProof2752.md) supplies
the following essential qualifications to the induction in LiveCounts.
Use unchanged usability, identical initial public data and the same tape
index on each skip. Never condition on a retained win or a hit.

* **D.** Use `miss` with left priority, and left unavailable then right
  unavailable for quarters, regardless of nonce. An earlier use of the
  varied hidden input skips before equality. Its own earlier output
  cannot be returned either. Seed requests fall back, and an available
  unary predecessor or two available pair children imply output
  availability by closure, contradicting present unavailability.
  Varying a row-two zero moves the physical quarter prescription while
  preserving the normalized record. At row 45 output degrees 34 and 33
  the inputs are low and guard respectively. All other missing inputs
  and quarter children use the ordinary m bound.
* **M.** The first eligible side depends on hidden status and the frozen
  exclusions, even when the other side also qualifies. Skip each candidate
  containing a hidden source before matching. Holding the full lift
  functions fixed then preserves visible replies. From 616, 274, 211
  tip indices the square pairing gives at most 25, 17, 15 indices on a
  side and at most five one level further down. Removing the selected
  index gives at most 24 exclusions. Normalization costs at most
  `m/(1−24m)` since m ≤ 2⁻¹²¹.
* **A.** Selection uses unavailability before physical equality. At an
  interior step the preceding word is strictly before the final word.
  Its own reply cannot have been released while its successor input is
  hidden. Moving the successor packet preserves the indexed answers
  and final endpoints. This costs at most rateC. At starts marginalize
  raw representatives first. Group across all columns of the same leaf
  group. The points 22·(leaf mod 12)+column+1 are distinct within it.
  Each leaf contributes at most two distinct opened points, even on
  repeated tickets. For t ≤ 2g ordered distinct openings, agreement on
  their values reproduces the prior transcript by induction. The test
  is at a new point. Interpolation leaves F^(2g+1−t) choices before
  and F^(2g−t) after a valid value is fixed, including t=2g. The
  resulting rate is 1/F. Out-of-range operands have zero mass.

The selection is unique within each case. Sum the class inequalities
over locations and indices and multiply both sides by the same grid
denominator. These implications require the local laws just listed.
Grid marginal equalities alone would leave the atom bounds unproved.

For budget the [observer classification §2](ReaderServiceRule2752.md)
covers seed, deep, guard, low, middle, upper interior, upper start and
padding by rows 6, 2, 8, 7, 1, 9, 10, 6 in that order. It includes
nonzero spare operands, unprescribed quarter nonces in the decoder and
repeated padding. Apply [charge_le_row and stepCharge_split](../../src/ReaderLiveFees2752.lean)
at each active index and use zero ≤ actual fee elsewhere. Summing gives
exactly the requested left side with readerGamma' in budget and readerGamma
in eM. The same inequality holds on zero-extended copies by nonnegativity.
This avoids charging a full inactive row against a reduced fee.

## Bucket test and first issuance

| Input from [IssueBuckets §§2–4](ReaderIssueBuckets2752.md) | Verdict | Scope |
|---|---|---|
| Extra short-event price, all four rows | PASS | Old reference lengths, charged once before weakening. |
| Prefix through first stopping response | PASS | Capped log, nonshort, with suspended states below. |
| `ft.issue` | PASS | HT2, judge 3, active carry from HT3. |
| `fs.issue` | PASS | HT1, judge 2, active carry from HT2. |
| `fb.issue` | PASS | HT0, judge 1, active carry from HT1. |
| `fo.issue` | PASS | Owner, judge 0, corrected isolated entry above. |
| Applying those four machine identifications to baseline `images2752` | FAIL | No equivalence or separate baseline traversal is supplied. |

The four positive issue verdicts use the capped log image with instruction
digest beginning `eb9d8170d58f`, the reference split, embedding and
nonshort conditions of [ShortListsLog](ReaderShortListsLog2752.md), the
judge correspondence of [FirstPass](ReaderFirstPass2752.md) and the
paired proof cited above §§3.1–3.4. The pre-cap log at the review revision
has digest beginning `955d7e95a00b`. Use the capped image explicitly.
The top carry in the actual call is the opposite tip remainder. In
[attached](../../generators/sign_image_2752.py) the path at layer 3
writes TARGET before the HT2 call, which clears PAD. A zero target in a
model entry needs its own justification.

**Price.** Before the first stop, each new nondraw address is determined
by earlier replies and fresh by the header, ordered distinct child pair
or first menu fill. A stopped transcript of r fresh answers has mass
2^(−256r), including an answer that causes the stop. Complete the unused
prospective slots independently. This permits an unconditional union
bound on the two prospective root children. The modulus is the parent's,
in particular 90 at HT2. The incomplete low-120-bit interval on both
lists costs at most 2nd/2¹²⁰ < 2⁻⁹⁸.

I recomputed the integer comparison with A=258(d−1),
L=2^v · 2d · binom(n,257) · (d−1)^(n−257) · A and
R=d^n · (A−(n−257)). The ratio after term 257 is at most (n−257)/A < 1,
so L < R suffices.

| n | d | v | bits L | bits R | Exact comparison |
|---:|---:|---:|---:|---:|---|
| 9667 | 128 | 191 | 67683 | 67684 | L < R |
| 10611 | 124 | 159 | 73806 | 73806 | L < R |
| 9270 | 78 | 85 | 58279 | 58280 | L < R |
| 10988 | 90 | 79 | 71346 | 71347 | L < R |

The owner slack 39/2⁴⁶ exceeds 2⁻⁹¹+2⁻¹⁹¹+2⁻⁹⁸.
The smallest HT slack 1279/2⁶² exceeds 2⁻⁸⁷+2⁻⁹⁸+2⁻⁷⁹.
Use [any_short_le](../../src/Uniform2752JoinTails.lean) before weakening,
keeping repeat costs separate. This reviews the added charge only.

**Prefix.** At half-step 2j+b demand the next supplier from counts
(j+b,j). Freeze the opposite prefix of length j+b during the sweep.
For b=0 the strip has larger left index, for b=1 the right index is
at least the left, including the diagonal. This partitions the square.
The height induction needs only prefixes of the original capacities.
Keep actual frame starts and limits. A menu hit reads the completed
cached endpoint and links. On a miss publish them before setting the
flag. Distinctness avoids the deeper twin veto. At a root child at
most 255 older entries in the same tag precede insertion, so neither
the twin nor the 256th unequal comparison fires. The increasing chain
gives the same order as filtering the opposite prefix.

Keep a pending output after advancing the cursor and before publishing
END. For a pending offer the saved partner link is at slot+28 and the
cursor has consumed one more match than the completed count t. Debit
credit **before** the callback, leaving credit−(t+1), at least the
reference remainder. Resume only after a continuing reply. This is
why the larger capacities cannot introduce an extra offer before the
reference acceptance.

**Issue.** By [exhausted](../../src/HonestRetryTape.lean) either empty
budget gives true. At positive budgets a skip advances the tape, a
refusal also decrements 14−PAD, and acceptance returns false immediately.
Thus false forces acceptance within the prefix before refusal fourteen,
possibly on the last credit. The same ordered pair, carry and indexed
reply give the same judge decision. The first acceptance returns one
without another lookup. An upper zero witness would be a completed
invocation with these same inputs, contradicting the prefix. Disabled
tags have no zero witnesses. For the owner, `fresh` gives exactly the
installed block and `t_hi` preserves the carry. Apply the argument to
the corrected isolated run. This is the existential first return required
by [OwnerFacts](../../src/Uniform2752MaskFirstFacts.lean).

At the review revision, running
`python3 -I -B docs/reduction/scripts/ReaderRowsShortLog2752.py`
verified the image digests, endpoint and split checks, rate checks and
1,809 nonshort plus 691 short simulated trees. The simulations exercise
small capacities. The general prefix conclusion uses the induction above.
