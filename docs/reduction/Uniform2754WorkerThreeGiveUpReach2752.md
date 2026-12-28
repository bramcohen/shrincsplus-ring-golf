# Reached calls and the give-up loop at 2,752 bytes

Fix the secret key and message, and sample the random oracle.
Let **exhaustion** mean running out of 2²⁵ digests or 26 paid
slots before issue. Under the local search hypotheses below,
the redesigned signer satisfies

    Pr[good key and loop exhaustion] ≤ 2^−395 · Pr[good key].

This paper bound covers completed decisions. A cutoff in the
middle of a visit needs separate treatment. Section 7 states
what an application to the binary still owes.

There are two ways to use the result.

* The exact log admits the four [run fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752GiveUpRunReach.lean#L26-L51)
  requested in [the row-cover question](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/docs/reduction/SignerGiveUpCover2752.md#6-what-the-2752-restatement-of-the-give-up-chain-then-needs).
  It has a fresh tail on **every** paid visit.
* The literal [`CandidateJob`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752GiveUpRates.lean#L54-L101)
  fixes `Digest.select` and asks about whole footprints. We give
  its three definitions and nine facts for a comparison loop with the
  same enlarged searches. Exact-log exhaustion implies comparison
  exhaustion, pointwise. This route can use `rates` and `moves`
  as stated. It requires no change to the signer.

## 1. What a visit returns

Write `N = 2^25`, `W = BitVec 256`. Fix the loaded entry `s` for
message `m`, the secret, and a mark function μ. A selection starts
from [`Digest.pick μ`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752DigestCensus.lean#L17-L37).
Write δ for the digest, leaving `a` for the first digit of the
place `p = (a,b,c,d)`. The digit ranges have sizes 512, 992, 512,
412. Write `P = a + 512(b + 1024(c + 512d))`.

The loop reads the digest. The paid visit takes the nonce, δ
and p as arguments and returns a left stage on its first
completed zero, or a right unit on four successes. Allow both passes,
including filtering and restarts, until the decision.
Only this decision is needed. The stage number decreases in time.

| k | Search and left result | Address αₖ | Test against a failure here |
|---:|---|---|---|
| 3 | HT2, `third` | d | row byte |
| 2 | HT1, `second` | c + 512d | pair bit |
| 1 | HT0, `first` | b + 1024(c + 512d) | even log key 2⌊P/512⌋ |
| 0 | owner, `owner` | P | odd log key 2P + 1 |

Let E be [`SignerLog.History.select'`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/SignLogHistory2752.lean#L192-L224).
It keeps a pick precisely if no entry `(q,t)` has
`α_t(q) = α_t(p)`, identifying stages with their indices.
Let B be [`Digest.select`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752DigestRates.lean#L14-L35).
It tests just the first two rows of the table. Both use the
same mark, process the same next digest on a skip, and add
one record only on a retry. The pair byte and bit recover
`d,c` by division with remainder. Parity separates the two log
keys and the field widths recover the suffixes. Only occupied
log words matter. This is the history interpretation of
[the bitmap and log](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/docs/reduction/FSOwnerPrefix2752.md#pair-mass-and-exact-exclusions).

We use the search rules of [Strict service §§8–10](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/docs/reduction/RetryService2752.md)
and [Local rows §§1–4](Uniform2754WorkerThreeLocalRows.md).
Here are the local premises needed for this use.

1. Launch HT2 after the top path. A tree zero returns immediately.
   A one supplies the selected arrays and path to the next
   launch. The owner follows HT0. The incoming carry is in
   `Fin (newCT k)`. In all six signing routines the fourteenth
   refusal, callback result 4, causes a **local zero** even
   on the last credit. An accepted last offer succeeds off
   the duplicate veto.
2. Use the initialized frames, value masks, packet constructors,
   menu cache, comparison order and callback semantics of those
   notes, at the enlarged capacities in §5. In particular a
   resumed search keeps its partner cursor, and a new launch
   resets its counters, live cache flags and veto flag. Stored
   marks or ticket captures affect the opening, never the choice
   of a match. Searches give total decisions in this model.
3. The common inputs in §2 come from the fixed input and the
   common cells alone. On the good-key piece they supply valid
   top data. Search inputs and exits obey these rules on arbitrary
   choices of the other blocks, including the comparison visits
   that would hit the log. No future issue is stipulated.

## 2. Four fields for the calls

Use full physical packets as coordinates. Put in G the key
event and mark computation, fixed HT3 cells, coefficient and
group calls, chain calls including secret-derived starts, and
the deeper ring through row 2 inclusive. Reserve the seed
separately. Use whole operand classes at all addresses. The
remaining search blocks are

| Block | Contents at the address in §1 |
|---|---|
| J₃ | HT2 tips and joins, judge layer 3 |
| J₂ | HT1 tips and joins, judge layer 2 |
| J₁ | HT0 tips and joins, judge layer 1 |
| J₀ | quarter and half rows at all degrees, owner tips and joins, judge layer 0 |

Write `J_k(p)` for the addressed block. For separation use
[Failure scope §§2–3](Uniform2754WorkerThreeFailureScope.md),
[Physical menu §2.1](Uniform2754WorkerThreePhysicalMenu.md#21-the-addresses)
and [Issue log §4.1](Uniform2754WorkerThreeIssueLog.md#41-existence-before-sampling-the-message-answers).
For HT tips, second tips and joins the low 16 bits equal
`4096(k−1)` plus 256, 2304 and 512 respectively. Word one
recovers the tree. Judge headers have low twelve bits
`4 + 256k`, and the leaf and parent tree recover the address
with radix 1024 at k=1 and 512 at the other HT layers.
Ring headers start with `231 + 256P` and separate row and
degree in the remaining fields. In particular the row field
at bit 90 separates rows 0–1 from 2–45. Owner tips and joins
have kinds 5 and 6. Equal block coordinates force
equal k and equal αₖ. G and the seed miss the blocks. No such
coordinate is a tag-3 message query. In particular **do not
freeze the search tips** with their common chain inputs.

Choose one finite D containing these classes, the seed and
`pool s`. Include the syntactic footprints of the two seeded
loops and the actual sign run, each paired with the key
test. The local classes fit in the set of all single-block
packets. Extra independent coordinates integrate out by
restriction. [`RetryPrefix.Signing`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/SignRetryPrefix2752.lean#L49-L67)
permits this choice. We need no assertion that a minimal
`signDomain` contains unused operands.

The following sets are restricted to D. Take `base = G`.

    foot p t = F(p,t) = G ∪ ⋃_{t ≤ k ≤ 3} J_k(p)
    full p   = U(p)   = F(p,0).

For **`outside_fail`**, induct up to the returning zero. The
shifts 28, 19, 9 select the three HT addresses. Leaf preparation
uses common cells. Tip calls, including a second tip packet
with its nonce, and nonroot appends stay in the current tree.
A root callback uses its two ordered operands at that same
address and draw layer. Failed comparisons, suspension,
completion and filtering introduce no other class. A zero
precedes path and reveal. On one, stored data supply both,
so descent uses only earlier blocks and G up to the next
launch. At the owner, a cache hit uses initialized data, a
miss uses quarter and half calls in J₀ down to degree zero.
Owner joins and callbacks stay there. This exhausts the
queries through a failure t, proving containment in F(p,t).
Continuing through owner success also proves **`outside_full`**.
The log update and counter change make no query.

For the literal quantifiers over arbitrary salts, digests,
places and hashes one can implement this decision as a finite
oracle program. Read G, then read the whole current block
before evaluating each stage, descending only on success.
Evaluate the local deterministic routines on the restrictions
just read. On malformed auxiliary data take a pure right exit.
The preceding induction gives the same decision on matched
inputs. In this implementation even **inconsistent** answer
branches query only U(p). This gives the syntactic footprint
bound by induction on the finite reads. It also gives
`Loop.VisitReads` at every hash, since the paid program never
asks the message family. The extra reads are for a comparison
of decisions only. Run containment for a machine on consistent
hashes alone would not prove this footprint statement.

## 3. Protected coordinates and readiness

Work on a piece where the real mark is μ. Let `lostμ` test
the original key failure **or** a mark different from μ, as
in [Marks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752GiveUpMarks.lean#L1-L31).
Its entire footprint lies in G and misses the message family.
For B use this guarded visit. First compute `lostμ` and return
right unit immediately if true. Otherwise use §2. This changes
nothing on the piece. It will give the all-environment
`ready_start` of `CandidateJob`. E can use the same guard.

Use an environment `x = (x₁,x₂)` of outside answers `D → W`
and a tape `Fin N → W`. The table hides the message family,
then restores tape answers at the seed-based salt positions.
At fuel `n+1` the current index is `i = N−(n+1)`. The loaded
message and `N ≤ 2^64` give [`table_current`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752GiveUpJob.lean#L109-L123).
Distinct offsets below N remain distinct modulo 2⁹². Write
`good x` for `lostμ = false` on the extended outside table.
The restored table gives the same answer by separation.

Here are the three definitions. Histories fs contain failures newest
first. Choose one of the following locks and use its selector S.

    E, reached calls    L(fs) = G ∪ {seed} ∪ ⋃_{(q,t)∈fs} F(q,t)
    B, whole footprint  L(fs) = G ∪ {seed} ∪ ⋃_{(q,t)∈fs} U(q)
    locked fs = L(fs)
    keep fs δ = D                             if S fs δ = none
                L(fs) ∪ (D ∖ U(p))            if S fs δ = some p.

For `ready r k fs x` require `|fs| + k = 26`, `r ≤ N` and
[`Established`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752GiveUpReady.lean#L68-L105)
with selector S. Explicitly, for each entry `(q,t)` there is
an `n'` with `r ≤ n' < N` such that the tape digest at
`N−(n'+1)` selects q from its **older** history and the visit
at that nonce and digest on `table s x` returns left t. For
the unguarded visit on the good-key support add `good x` to
readiness, as in `ReadyStrong`. The guarded version above
uses no such conjunct.

**Six elementary fields.** The seed summand gives `seed_locked`.
Union gives `safe` and `grow`, even for formal histories.
The empty history gives `ready_start` for every x in the
guarded version. For `ready_next` keep x fixed. A skip from
`(n+1,k+1)` leaves `k+1` slots and fs unchanged. A retry leaves
k slots and adds the actual selected pair at the head with
witness `n`, by `table_current`. Both weaken the old lower
bound from `n+1` to n. Issue has no `Next`. The count identity
at `k+1` gives `ready_length`, namely `|fs| ≤ 25`.

**Two coverage fields.** Use [`Refresh.Covers`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/RefreshFrame2752.lean#L33-L45)
for B and [`RunCovers`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752RunCovers.lean#L22-L36)
for E. Both include seed protection.

* `move_covers` is evaluated at x with the **successor** lock.
  A skip has no selected visit. On retry the successor contains
  U(p) for B or F(p,t) for E, enough respectively for every
  branch or for the failing run on the restored table.
* For `fresh_covers` fix the fresh pair `(δ,w)`. Let z install
  δ at i and repaint all outside cells off L with w. Evaluate
  the cover at **z**, with allowed set `L ∪ (keep fs δ)ᶜ`.
  A skip is vacuous. For a selection this set contains U(p).
  That suffices even on success and at `prefixHash s n z`,
  which shows the tape only through i. The seed remains in L.

For clarity, let y instead repaint only off `keep fs δ` and
install the same δ. On a selection y and z agree on U(p).
The same seed, nonce and digest therefore give the same
decision at the full table of y and in `frame` at z. This is
[`eqFrame`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/RefreshFrame2752.lean#L139-L153)
or its [run version](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752RunFrame.lean#L55-L69).
On a skip both decisions already agree.

The relation `Free L r x y` preserves L and the tape strictly
below `N−r`. It preserves good and all old witnesses. Indeed
their tape indices are below this cut, and a call-by-call
induction uses F(q,t) to reproduce each failed run at the
same nonce. On a successor class use `r = n` and the successor
lock. This includes i and preserves the current decision as
well as the previous class. This is the stopping property
needed for the weighted prefix argument.

## 4. Why even the whole lock works here

Assume E selects p, or B selects p with `¬ Digest.used fs p`.
In the second case there is no shared **triple** (b,c,d),
so E would also select p from this history. A first
or owner log hit would share the triple.

Suppose `(q,t)` shares the address of stage k with p. Every
higher address agrees too. If `t ≥ k`, the address at t
agrees and E would have excluded p. Thus **t < k**. By
the witness in §3 this record actually reached and passed k.
This argument applies even to a block included just because
we took U(q). No extra, unexamined block of q can intersect
p's search. Without `Established` the label t alone would
not prove a successful search at x.

The shared stages form an initial segment in descending order.
If there is no overlap put `i₀ = 3`. Otherwise let `i₀+1` be
the smallest shared index. Index zero cannot be shared. One
record at `i₀+1` witnesses all the stages above `i₀`. Below
that segment the blocks `J_k(p)`, `k ≤ i₀`, are disjoint from
L. These are also the cases of
[`fresh_unshared`, `shared_tail`, `shared_upper`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/SignRows2752.lean#L67-L114).

For replay, start with the fixed top choice. At a shared HT
address the higher tree and the leaf taken in it agree, so
the incoming carry agrees. All cells of the current search
are held fixed. Induct on the initialized cursors, appends,
comparisons and callbacks, including a restart. They make
the same choices. A different marked leaf below the address
can change the saved path and the **next** carry, while
preserving this search's decision. Thus every shared stage
succeeds for every w. At a fixed full p the HT0 descent also
agrees. The same menu calls, owner target and decisions then
recur even for a different nonce or digest selecting p.
Here we use [Upper inputs §§5–6](Uniform2754WorkerThreeUpperInputs.md)
and [Issue log §4.1](Uniform2754WorkerThreeIssueLog.md#41-existence-before-sampling-the-message-answers)
with the new limits and local refusal exit throughout.

This explains a distinction between the interfaces.
[`GiveUpJob`'s `Reach`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752GiveUpJob.lean#L47-L72)
asks for `foot`, `outside`, `family` and a `fresh_visit` with
**only count conditions** on the history. U and §2 give its
first three fields. To see the missing premise, take a good
table where HT2 at d fails and insert a fictitious owner
failure sharing d with a different c. A picked p at d with
this new c passes B's tests and is unused. Locking HT2 at d
would then force retry on every repaint. This is why we
bypass the count-only helper. `CandidateJob` itself permits
exactly the readiness predicate in §3.

## 5. The ninth field on one sample space

Fix the ready state, δ and p from §4. Construct **one**
[`FreshRetry.Visit`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/FreshRetryRows.lean#L18-L93)
on `Ω = D → W` before choosing w, such that

    ∀ w, retried (frame J s n fs L x (δ,w)) = 1 → v.fails w.    (1)

Here J has selector S and the indicated visit. For B use
`¬ Digest.used fs p`. For E no such proviso is needed.

### Draw addresses and policy

For a fresh k take as Δ the entire judge packet class at
`α_k(p)`. The header fixes the layer and position. The
payload specifies two ordered 128-bit arguments, giving
`size = 2^256` and index `u + 2^128 v`. The packet carries **no offer ordinal**.
Injectivity will come from the lists. Take `Prefix = ((D ∖ Δ) → W)`, with the domain understood
as the subtype of D outside Δ. Restriction, reindexing answers
by `BitVec.toFin`, and disjoint pasting give the required
bijection `Ω ≃ Prefix × Table size`. These types are finite
and inhabited.

The prefix and fixed data determine all earlier stages and
the carry at this launch. For an unreached launch use zero.
The nondraw packets of this block are fresh even with the
higher blocks fixed. Use [the strict policy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752CarryPath.lean#L84-L105)
with unit state, constant request equal to that carry,
`wide = false`, and unit initial and next states. No
initialization reads an offer answer. The following comparison
length O is exactly `(data k).offers`.

| k | O | Physical limit | Pairs tested for repetition |
|---:|---:|---:|---:|
| 0, width 16 | 722181 | 1150000 | 173341810 |
| 0, width 32 | 722181 | 1150000 | 171714530 |
| 0, width 64 | 722181 | 1150000 | 172077378 |
| 1 | 898520 | 1100000 | 162392136 |
| 2 | 1090041 | 1090041 | 108604602 |
| 3 | 1328199 | 1328199 | 144008104 |

### Complete lists on the actual Ω

Use [prefix projection](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/docs/reduction/FSOwnerPrefix2752.md#loss-under-projection)
and [Strict service §10](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/docs/reduction/RetryService2752.md#L726-L829).
Allocate all old nondraw output slots first, bottom up,
then the added slots in the same dependency order. Include
both calls at double tips and every degree of each quarter
and half. The old root count is tested before extending.
An entry takes its full reply from the packet specified
by earlier values. Use actual addresses until the first
within-list repeat or supply defect. Thereafter use unused
nondraw coordinates in fixed order for **all** remaining
slots. One binary nonroot header already allows two 119-bit
operands, more than enough for padding. Keep auxiliary
coordinates separate.

These reads give a permutation of the nondraw replies.
Before the stop, sites, nonces and degrees distinguish the
source calls. Unary arguments are distinct within a degree,
and ordered pairs of distinct child values identify the
two child indices. Thus each next address is new and is
known from preceding replies. After padding, append unused
cells in canonical order. Scatter by the identical rule to
invert. This proves the product law for all slots **including
unused slots**, with the rest of Ω carried along. It does
not condition on successful generation.

Set `short` to the union of an **old** shortage test and
any within-list retained-value repeat in the **enlarged**
arrays. Test each on the complete slots. A supply stop during
extension need not enter `short`. At each join the two strips
with maximum child index j precede those with maximum j+1.
The entire old square therefore occurs first. By induction
on height, off `short` every old target is reached within
that square, with both children still in their old quotas.
Resumption begins after the last inspected pair. No full
child causes an early transfer, and no twin sets the veto
before these offers. This proves agreement through O or the
first decisive callback, even if later extension fails.

Off `short` use these O ordered pairs in scan order for
`address`. They are distinct by the within-list tests and
the enumeration of the square. On `short` use the first O
numerical indices. Both prescriptions are embeddings known
from the prefix. This supplies all fields of `Row`.

### The two certificates

Each tested repeat forces equality of at least the low 119
independent bits of two slots. The last column sums
`choose(cap,2)` over nonroot lists, including all eight
degrees of each menu list. Every count is below 2²⁸, so the
union costs less than 2⁻⁹¹. This is a union bound, with no
conditioning on the old counts.

* **`first`.** At owner widths 16, 32, 64 the original
  [shortage profile](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2754Shortage.lean#L12-L62)
  gives 39, 17, 27 units of 1023/2⁴⁶, respectively.
  The two modulus-one levels have sufficient square size.
  Thus even `39·1023/2^46 + 2^−91 < 39/2^36 ≤ loss 0`.
* **`lower j` for k = j+1.** A scalar loss inequality alone
  would leave [`JoinTails.Cover`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752JoinTails.lean#L139-L165)
  unfilled. Use [`Trees.sites j`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752TreeSites.lean#L48-L74)
  with 255, 247, 255 sites. In HT1 the final eight depth-seven
  tests have modulus one. All full joins satisfy `target ≤ m²`.
  At each charged site use the fixed disjoint sets of its two
  old child lists. Their sizes and the modulus and threshold
  are the depth profile. Matching uses the low 120 bits.
  Double tips retaining 119 feed only modulus-one joins.

  In detail, use the permutation above and split each relevant
  last answer into low 120 bits and the rest. This gives
  `Ω ≃ Rest × (Fin a → Fin (2^120))` with one slot number per
  old nonroot entry. For this site take the `Pad`, `addresses`,
  `left` and `right` of [`residueDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752JoinTails.lean#L179-L250)
  on the slot factor. Carry Rest in its prefix and compose
  its split with this equivalence. Swapping the residue with
  the pad on complete modulus blocks is an involution. If
  the child slots are complete, their extracted residues
  equal the old residues **for every pad**, as required by
  `Draw.short`. Put any incomplete child slot at any site in
  `remainder`. Its probability is bounded by

      255 · 2^15 · 2^9 / 2^120 < 2^−88 ≤ 2^−87

  by [the incomplete-block estimate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752JoinTails.lean#L298-L355).
  Take the repeat union for `other`, within 2⁻⁸⁶.
  A short row outside these two events has a deficient old
  match count at an active site. The indicated draw is short,
  proving `covers` on Ω.

### Inclusion

At an already replayed stage take a row with the raw Δ split,
the first O indices, strict request zero and `short = False`.
Its shortage certificate has empty sites and false exceptional
events. The row need not simulate the locked answers. On a
guarded bad-key table take such rows everywhere, since a
selected visit immediately returns right. The guard is fixed
across all w.

On a good table a retry has a first failed stage k in the
fresh tail by §4. On this block the frame sees w itself.
Off `short`, compare the first O callbacks with
[`CarryPath.stops`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752CarryTable.lean#L28-L37).
A cutoff miss in the word decoder or a carry mismatch spends
only an offer. A matched refusal also spends one of fourteen
refusals. A strict acceptance wins even on offer O. By the
[draw identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752DrawJudge.lean#L61-L82)
and the local refusal exit, failure in or after this prefix
requires the comparison scan to have exhausted a counter.
So `short ∨ stops` holds at k, proving (1). The four row
splits may differ. All events are on the **same w**, and
`Visit.le` uses only their marginal bounds.

## 6. Which exhaustion event is larger?

Couple B and E on the **same fixed table** at the new limits.
Run them together from the empty history until either stops.
At each common digest boundary the following invariant holds.

1. The next index agrees, and B has at most as many slots left.
2. The two sets of recorded `(stage, address)` keys agree,
   ignoring multiplicity.

A failed pick or a bitmap hit skips both. If E selects, B
selects the same p. The two visits have identical inputs and
decisions. Either both issue or both append the same failure.
In the remaining case only the log excludes p. The matching
earlier record completed a zero at HT0 or owner. For HT0 its
triple fixes the higher path and this search. For owner P
also fixes the last carry, width and menu. The replay argument
of §4 therefore forces the identical first zero on B. The
additional entry repeats a key, consumes a slot only on B
and leaves both bitmap sets unchanged. Both advance one digest.

Thus a B issue implies an E issue at the same index, even on
the final digest or final B slot. If B stops earlier without
issue the desired implication already holds. If E runs out
of slots, B has none left, and exhaustion of common fuel is
simultaneous. Hence

    E gives up  ⇒  B gives up.                                   (2)

The reverse implication can fail when repeated zeros spend
the last B slot. This proof transfers neither paid work nor
the distribution of successful outputs.

## 7. Rates, joint weight and the image boundary

The nine fields in §§3–5 instantiate `CandidateJob` for B.
For its alternative `RunReach` and `Gate` route one may use
the smaller reached lock also for B. Sections 3–5 prove the
same assertions with failing calls in `move_covers` and
`good` in `ReadyStrong`. For E the proofs use `select'`
throughout. The fixed-selector definitions of `job` and
`RunJob` do not make that substitution automatically.

Here is the arithmetic at a ready history of length j. From
[the digest law](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752DigestCensus.lean#L66-L109)
and [the rate bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752DigestRates.lean#L37-L65)
the total lost pick mass is at most `j·lastMax`. Indeed each
exclusion fixes d, even when it also fixes finer digits.
Thus for either selector

    Pr[select] ≥ acceptance − j·lastMax ≥ 123456/10^10 ≥ 1/120000.
    Pr[select] ≤ acceptance ≤ 1320465/10^11.

For B pay the entire mass of a selected used triple, at most
`j·683/10^16`. For all other selections use (1) and
`sumShare = 313625551/171798691840000`. The bounds of
[`frame_le`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/FreshRetryFrame.lean#L23-L49)
and [`ceiling_le`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/FreshRetry2752.lean#L10-L24) give

    Pr[retry] ≤ (1320465/10^11)·sumShare + j·683/10^16
              ≤ 25814/10^15 < 1/10^10.

For E one may take `used = False` and omit the second term.
These probabilities average the **fresh pair** at fixed
ready data. To pass to the weighted environment, exchange δ
with the current tape word first, then exchange the outside
coordinates off the keep set chosen by the new δ. Each
exchange is invertible in this order with the inverse steps
reversed. By [`refreshMean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Refresh2752.lean#L81-L103)
the mean is unchanged. The old prefix weight is constant on
this `Free` class, and §3 identifies the decision with the
comparison frame. This gives the two rates by
`Access.resample`. Successor stability in §3 gives the moves.
For B these are precisely [`rates` and `moves`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752GiveUpRates.lean#L171-L258).

Start with weight `1[good]`, constant on the initial class
because G is protected. More precisely apply [`event_le`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/RetryPrefixEvent2752.lean#L60-L78)
to the joint program testing `lostμ` and running seeded E,
with event `lostμ = false ∧ result = none`. Use B as the
bounding job.
Hiding the message family preserves the test. Equation (2)
supplies `gaveUp` for B, and `Loaded`, the tape length and
`VisitReads` give [`LocalStep`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752LoopTail.lean#L77-L103).
The mean initial weight is the probability of `lostμ = false`
by the eager table law. The recurrence with
`u = 1−1/120000`, `v = 1/10^10` has both zero edges equal
to one and

    H(n+1,k+1) = u H(n,k+1) + v H(n,k).

Issue contributes zero. The [tail theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/Uniform2752RetryH.lean#L45-L51)
gives `H(N,26) ≤ 2^−395`. By (2) this bounds the joint mass
of good and E exhaustion by `Pr[good]·2^−395` for each μ.
The events `lostμ = false` partition the original good-key
event. Sum their **weighted** bounds, including any zero-mass
pieces, to get the opening claim. No factor for the number
of marks occurs.

For [`Signing.joint`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2ca02461aa8ca7501c63223b2be76a1f0274837/src/SignRetryPrefix2752.lean#L114-L141)
use D above, separation and `VisitReads` from §2, the initial
weight from §3, and B's access, moves and rates. To conclude
the same bound for good and **no machine output** still
requires `Loaded` and the pointwise implication from no
output on a good table to E exhaustion. In particular this
requires the live-state initialization and frame invariants,
the changed callback and record sites, and the simulation
from an actual ready entry through the next decision and
back to the loop or issue. If that implication holds only
on runs within a resource bound, restrict the event covered
by the prefix argument accordingly and charge the other runs
separately. A truncated search supplies no failure witness.
