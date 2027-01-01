# R.12 — One reader desk per fresh tag

## Approach and verdict

Base `752b4c1cabb80f68be7993ab50bab8ba8622f7c9`. Use the raw row
construction in [R.13.2.2 §3](https://github.com/bramcohen/shrincsplus-ring-golf/blob/0193e4ac5180e53bf8e4e516ba66f74c4f89282c/docs/reduction/Carbon3PosteriorKernelR13.md)
and the distinction in [Catch C2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c76f7b8d130d4728f32f808f84147a699225197f/docs/reduction/ReaderRemaining44_45_2752.md).

The literal [R.12 type](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752ReaderInputs2752.lean)
is inhabited even by defaultTagLeafProjection. Alignment with an
arbitrary installed source does **not** follow from R.8 and R.13.2.2.
Those premises fix the tag and observation law. They impose no equation
on the tree, catalog, cache or release fields of a subsequent
[DirectData](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752NonceDirectCache.lean). In particular
the quantification over S cannot precede construction of the projection,
since [ConcretePopulationSpec](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/ReaderConcretePopulation2752.lean)
already takes its panels as an argument.

Here is a counterexample to inferring tree alignment from those premises.
On any occupied usable row, keep the entire posterior construction and
all its draws fixed. In the raw SignedRow field choose respectively
`Raw.done true` and `Raw.done false` as the tree, leaving the other
fields unchanged. Both modifications preserve every R.8 and R.13.2.2
equation by substitution. Neither pinnedRow nor scanInput nor
directSource overwrites that field. The same compiled tag tree cannot
equal both constructors. This refutes universal raw alignment. It does
not show that the intended installed source fails, or that a fee
inequality fails whenever two trees differ.

**Corrected statement.** Construct a raw installed source and the tag
projection together. Require the source to satisfy the visible-history
conditions below before forming S. Then the projection gives a single
strategy for all its copies, and the indicated local price and mark
conditions imply the two D1 fields. The conditions are explicit gaps
for the intended source. No proof of them is supplied by the posterior
count equality alone.

## Estimate

Estimated additional probability loss under these conditions is zero.
The proof below is pointwise. It neither redraws a selector nor discards
any positive row. All numeric constants and row indices below are exact,
measured by reading the linked definitions at the base revision. The
tape lengths and fee sums are derived symbolically.

## Worked construction before S

Write a positive tag as b = ((r, sk_dum, (), x), (ic, fib)), suppressing
subtype proofs. Here x is the **spliced** normalized table, ic is the
positive coin index and fib the entire positive selector. Use the
specific selector of R.13.2.2, not an arbitrary Draw. Define

    h = extend D ∅ (cleanTab x)
    z = TopReplay.normalized r h
    p = z.getD (0,0)
    carry b s label route ranks aux = Top.markFor p s.2.2.2.val
    coins b = (coinSample a).out ic.val
    pk b = (z.map (packetKey h)).getD 0

For carry use the Fin bound Top.token_lt, as in
[Signer.TopTokens.mark](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignTopTokens.lean). The remaining
arguments in [Carry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2754DrawPExactDraw.lean) are ignored.
Use this same carryOf in the kernel. cleanTab zeros low byte 3 and
applies the quarter mask elsewhere. Splicing changes only message cells,
all of low byte 3, so cleanTab x equals cleanTab of the unspliced table
pointwise. Thus the selector decoder and the panel use the same carry.
The default pair follows [scanInput](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752NonceTopInstalled.lean).
For key agreement on a successful scan, one must supply the same top
pair and agreement on [rootCells](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/ReaderInstalledKey2752.lean)
at the merge and successive repeat addresses. Then actualPacket gives
exactly pk b. The dummy secret is never used for a physical keygen.
On scan failure require the installed default key or exclude that case
on usable copies. Neither requirement is a consequence of same'.

### Descent to the visible inputs

Use raw copies indexed by fresh rows, a prefix, a suffix and both halves,
with the installed member correspondence fixed independently of panels.
Include every allowed initial slot b₀. For each copy take its raw reference
walk, its actual opening o, and its desired sign and uncached read replies.
This walk must be supplied by the direct construction, **before** the
reader desk. Do not run the projected player to decide what it should do.
For a reverse history es put E = es.map (annotate o). The following are
the only permissible indices, by [Desk](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752ReaderEmpty.lean).

* At a sign use (b,E,m,o m). Collect the reference payloads at all such
  occurrences in P. On the direct route the value is the ticket lookup
  `(o m).bind (fun k => (catalog k).bind (fun row => row.pack k))`
  by [Signing.issue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/ReaderInstalledPanel2752.lean), with
  selector none and the same opening. Require P to be subsingleton,
  including agreement on absence. In particular the digest must test
  accepted, not cache activity.
* At a fresh unframed nonpadding read use (b,E,q). For each occurrence
  with desired word y and current fallback word d, allow exactly
  `{some y} ∪ {none | d = y}`. Intersect over the occurrences to get W.
  Require nonempty W. Equivalently either all desired words agree or
  every occurrence accepts its own fallback. Indeed a common some
  forces the former and a common none forces the latter, and each
  alternative supplies a witness. Requiring all *returned* words to
  agree would incorrectly rule out independent tape replies.
* Require a common padding word per tag, and the framed reply
  `fib.val (l,H l)` for frame l and observed digest H. The latter follows
  on the posterior support from the forced selector coordinate in
  P_post, since a positive product cannot have a zero indicator.
  This identity uses the actual message word, never x's dummy word.
  Require repeats to return the cached value.

Define payload by the unique P value, default none on empty P. Define
partialWord by none if permitted by W and otherwise by the unique common
some. On unvisited inputs use none. Let bg be the common padding word
at padding (zero if unused) and zero elsewhere. Set Sheet.selector to
fib.val, Sheet.payload to payload, and Sheet.word E q w to some w for
framed or padding q and to partialWord E q otherwise. Use skip.bid as
the initial bid. This proves OnlyFor frame by the first branch. No
hidden receipt, posterior slot or future tape index is an input at use
time. The tests above are necessary and sufficient for these response
fields on the specified walks.

### A single action map

Fix for each usable reference step its required fee
`f_i = (actionTable2752 (r6Row B GD ω i)).fee`, computed from the
raw installed walk as in [LiveFees](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/ReaderInstalledLiveFees2752.lean).
For each copy with η and no terminal signal designate one suffix
position to witness the mark. This designation is proof data only.
For checkability, supply a reference balance sequence per copy starting
at the actual suffix balance, with the policy's transition at each step.
These sequences can instead be existentially quantified together with
the designations. For each free decision key (b,E,q) intersect over its
occurrences the following sets of [Action](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752ReaderFee.lean).

At balance e evaluate a candidate A as guarded A.bid if
`A.bid.rate.k ≤ e+1`, otherwise blank 0. Admit it iff the resulting fee
is at least f_i, its next balance is the specified one and, at a
designated position, its mark holds of the current tape answer.
Use the actual [act](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752ReaderService.lean) transition.
For copies without a fee requirement omit that test. At forced positions
test the identical conditions directly on the forced choice. The order is

| Snapshot | Forced choice |
|---|---|
| absent | blank 11 |
| done, sign or framed ask | blank 0 |
| padding, even cached | blank 6 |
| other cached ask | blank 0 |
| remaining Form ask | seedBid's silentBid 6 through the balance test |

Only the remaining fresh ordinary asks have a free key. Require every
such intersection nonempty. Define A(b,E,q) by classical choice once
per inhabited key, skip on unused keys. Finally set

    desk b = (Sheet b).desk.withActions (A b)

This is a definition on the raw data under a local feasibility premise.
The intersection is over **all** occurrences, including different tapes
and hidden halves. Choosing separately after seeing today's answer
would be invalid. In particular r6Kind's branches First, Star, HitMid,
DeepEvent, HitDQ, HitUp and default give respectively rows
6, 6, 1, 2, 7, 10 and 0 by [LiveKind.row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/ReaderLiveFees2752.lean).
A test on the hidden GD fields is not itself a legal desk algorithm.
The intersection permits different desired rows to share a dominating
action. The pointwise fee test is sufficient and can be stronger than
the consumer's total fee inequality.

## Alignment proof for the corrected statement

Install these four functions with TagLeafProjection.panels. By
[ReaderLeaf.physical](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752ReaderPanels.lean) this uses
quietScan, no grants, the empty labels and the seed-wrapped classifier.
Desk.same_panel preserves the responses and Desk.priced follows from
Action.fits. Pricing alone gives neither D1 field.

Fix b₀,b and a grid copy with gridTag = some b. Assume the raw-to-grid
identification preserves the tag, opening, compiled padded tree and
suffix tape. For Q ≥ 6, joinTape_tail identifies tape position 4+i
with suffix position i for i < Q−6. For Q < 6 the suffix is empty,
so any required mark must come from signal. By
[Sheet.specializedFor](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752ReaderSheet.lean) and
[PhysicalTag.at_suffix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752ReaderClock.lean) compare
the specialized machine to the reference walk. Induct on the suffix
index. At entry their trees agree and histories are empty. At a sign,
unpack_record supplies E and the payload rule gives the same option.
At a read the cache, frame, padding and W cases above give the same
word, using the same suffix coordinate when partialWord is none.
Thus the same continuation is selected and the next histories agree.
Done persists. Empty coordinates give unique release views. This
establishes the snapshots used by the classifier.

Induct simultaneously on balance. At a free ask Desk.read_action gives
exactly A(b,E,q).bid on the annotated history. Action.guarded_mark
identifies its target when admitted. At other snapshots unfold act and
seedBid in the order above. In each case the feasibility test gives
the next balance, the fee bound where required, and the designated
mark if any. This proves alignment without assuming the actual run
already obeys the reference balance schedule.

For usable ω sum the fee inequalities over i in range (Q−6), reindexing
by Fin ((Q−2)−4). The left side is rowFee and the right side is
ServiceTag.rateSum on cleanCore. This is h_suffix_fee. For every tagged
copy with η, either signal holds on terminalCore or the designated
index witnesses suffixHit on cleanCore. This is h_suffix_hit, including
copies outside usability if η is allowed there. These are precisely the
[ConcreteDirectSpec](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/ReaderInstalledSuffixBill2752.lean)
fields. For the idle branch require η off and the installed zero fee.
Cast the rational bound by cast_sum_le as in
[charge_bill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752ReaderBill.lean), then use
[suffix_bill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/ReaderSourceObservation2752.lean) for
`castQ (fee + ind η) ≤ s.bill g u`. At this revision
boundsOpenOfInputs assigns localPay directly with suffix_bill.

## What remains open

R.12 as a type is immediate. The aligned version needs the intended
raw source's key/tree and opening identification, P and W consistency,
and feasible common actions with the stated mark coverage and balances.
These are gaps, not a completed R.12 alignment proof. The counterexample
rules out deriving them for arbitrary raw sources. Proving them for one
specific producer, or constructing that producer jointly with this
desk, remains necessary. No Lean or build result is claimed.
