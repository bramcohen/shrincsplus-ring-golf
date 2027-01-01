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

**Correction after tracing compilation.** Varying SignedRow.tree
distinguishes raw rows only. SignedRow.compiled overwrites it. The
installed tree has a fixed formula, given below. In contrast the salt
survives compilation. For a member mapped to a fresh row and any
message m, let u be the start at m in obsHead_fresh. Set the raw
signing.salt at m to the 256-bit representation of (u+1) mod 2^92.
Every R.8 and posterior equation is unchanged. The installed start
differs from u since start reduces modulo 2^92. This disproves automatic
start identification for arbitrary DirectData. It does not show that
the resulting openings must differ, or that this is the intended salt.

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
    pk b = packetKey h p

For carry use the Fin bound Top.token_lt, as in
[Signer.TopTokens.mark](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignTopTokens.lean). The remaining
arguments in [Carry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2754DrawPExactDraw.lean) are ignored.
Use this same carryOf in the kernel. cleanTab zeros low byte 3 and
applies the quarter mask elsewhere. Splicing changes only message cells,
all of low byte 3, so cleanTab x equals cleanTab of the unspliced table
pointwise. Thus the selector decoder and the panel use the same carry.
The default pair follows [scanInput](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Uniform2752NonceTopInstalled.lean).

### Installed key and tree, including failure

The following source references are at the base revision above. Follow
Uniform2752NonceDirectCache.directSource through scanInput,
Uniform2752NonceColumnMenu.MenuSource.build and
ReaderInstalledCompiled2752.compiled. For member t write

    H = extend D ∅ (MemberTab.tab t)
    r = t.val.2.1.1
    p' = (TopReplay.normalized r H).getD (0,0).

The resulting tree is exactly treeAt a Q (coinAt T a D R t.val)
(packetKey H p'). Indeed pinnedRow edits input only, scanInput sets
the pair to p', directSource replaces selector, rows and accepted,
build edits input only, and compiled uses that pair unconditionally.
On the physical side directScan supplies scanAt to generated, which
uses actualDefaultPacket. Thus the formula also covers top failure.

**Raw counterexample to the former zero-key default.** Set every
one-block reply to zero except the following two disjoint classes.
Return the 256-bit value one on every joinQuery at heap node 3 and
on every Pk.repeatQ 1. This assignment fits D because Bank.book
contains the one-block queries. The relevant headers all have low
byte zero, so the message and quarter erasures (bytes 3 and 231)
preserve them. In Top2752Scan the root children 2 and 3 use kind 2,
layer 3, index 0 or 1 respectively and height field 7. In
Alias29TreePackets.packHdr0 that index occupies bits 16 through 27.
Pk.repeatQ uses height field 8, with the repeat number starting at
bit 33 (Alias29PkQueries). Hence the classes are disjoint even with
the high mask. merkleNodeOf sends zero and one to zero and one.

Every entry of child 2 has value zero and every entry of child 3
has value one. This is invariant under askP and under askB in both
moreB and useB. Reusing an entry preserves it. Empty children
supply no pair. The root compares residues modulo 524288
(Uniform2752TopScan.row 1), so neither firstPass nor recovery's
rootPick can find a pair. Consequently z is none. Finalization on
(0,0) yields pkSumOf = 0 and final reply one, hence pkRootOf = 5,
where the old formula gave zero. This is a counterexample on raw
tables. No claim about usability of this table is required for the
corrected identity or established by this example.

For the tag comparison take H from the transported fresh table.
The quarter shift, message splice and cleanTab do not change any
top scan or root packet. For the scan, the mixed leaf computation
uses the same r and ordinary chain cells. Apply extra_scan_fixed
with agreement on these cells and the kept tip and join queries
(all circuit tag 0). This gives p = p'. For the root use agreement
at merge, then repeat 0 at its common reply, then repeat 1 at the
next common reply, giving packetKey h p = packetKey H p'. With the
coin index preserved by transport, unfolding treeAt gives exactly
PhysicalTag.tree. This comparison requires the stated correspondence
of the member with the raw fresh row.

### First missing producer input

At this revision ReaderPaidCylinder2752.paidFocusedCalls takes a
base : Calls D and a signing input. ReaderConcretePopulation2752
instead supplies bank a Q, a subset proof, as the base, with no
signing input. Even the HT3 selector is inherited from base.ht3.
Separately, directSource takes a DirectData d. The construction
preserves (d.row t).signing.salt and game and installs d.accepted
and d.catalog. Neither the subset proof nor the definition of
directSource specifies those functions. To establish opening
agreement supply the concrete d, its correspondence to the posterior
slot and the missing Calls arguments. Then prove equality of starts,
game configuration and digest on all salt-message pairs. Congruence
of opening gives the required ticket. The start counterexample above
pinpoints why this step cannot follow just by unfolding the wrappers.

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
raw source's member correspondence and opening identification, P and W consistency,
and feasible common actions with the stated mark coverage and balances.
These are gaps, not a completed R.12 alignment proof. The counterexample
rules out deriving them for arbitrary raw sources. Proving them for one
specific producer, or constructing that producer jointly with this
desk, remains necessary. No Lean or build result is claimed.
