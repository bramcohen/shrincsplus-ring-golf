# Nonce replay on the installed signer

The statements use SignerLog.sub, the target stages at 3dd9a2d99,
the PM destination of ReaderPMPhysical2752, and the LocalRecord replay
from LocalRecordCuts2752. The starting interface is
[NonceRisk2752](NonceRisk2752.md). This note distinguishes an isolated
record from the public service prefix.

## Exact deletion addresses

For p : FitsCert.P, z : Zeros p, j : Nonces p, prove

    packetRow : row2752 (ringQuery (packets p z j)) = some (.leaf p).

The packet is definitionally the query of OwnerModel.Atom.ring with
row 1, site siteIndex p j.1, degree 7, nonce j.2 and the two labels
z j.1. In particular Keys.pos and Physical.packed have identical
nested radix expressions. Apply Atom.row. This includes all five
nonces and does not depend on a successful or examined menu.

## A RecordRun for a target computation

Fix hb : Bank.book ⊆ D and a PM fibre equation

    retain (quarter_book hb) p deep b old =
      retain (quarter_book hb) p deep c newTable.

Write Away p q for row2752 q ≠ some (.leaf p). For any
program x : OracleComp HashSpec α with QAll (Away p) x, construct

    isolatedRun : RecordRun D B (Option α) p.

Use a complete isolated evaluation as a single transition. Initially
there is no output. The next state is some (evalWithAnswerFn h x),
where h extends the given table with empty cache and zero elsewhere.
Read all coordinates in D satisfying Away p. These form a conservative
support. Every actual query belongs to the footprint and hence is away.
Agreement of tables on the support implies agreement of extended hashes
on every call, including outside D. Apply eval_on_calls. Any deleted
coordinate in the support contradicts packetRow. Now RecordRun.agree at
one gives equality of the two outputs by injectivity of some. This
supplies the locality, initialization, step and misses fields directly.

Concrete instances are the three upper stages s3, s2, s1 of S sk m sa a
with any incoming carries, and s0 at any place other than p. The
stage3 through stage0 guards force a classified read to have exactly
their address. None of the three upper constructors is a leaf.
For a whole visit at r ≠ p, ownRows forces a classified read to be
addr i.val r for one of four indices. Only index zero is a leaf and
would force r = p. Thus a whole visit there is an isolated record,
including startup and all intermediate dependencies. At p this argument
only covers the upper stages. In particular it must not be applied to
the owner at p.

These instances are for arbitrary equal retained projections. Taking
the tables to be destination copies and deep to be deepAtPlace gives
the same cells as physicalIssue by actualCells. RecordTests uses an
arbitrary fixed test on the common output, with the time index as its
other input. There is no condition on which branch the computation took.

## A first public request in Run

Use the gate G, the service of its own schema and tape d, raw tree t and
label vector x. A quarter locator L takes the packed position and the
site index to the two required zero locations. Require the address
identity G.Q.zeros r = L r.p r.site for quarter packets. This identity
is a property of the gate layout, independent of history. Define

    siteZeros p i = (G.Q.Z left, G.Q.Z right)
      where (left,right) = L (widen (packed p)) (siteIndex p i)
    deletedAt p i = ∃ j es, Ask service t x i
      (ringQuery (packets p (siteZeros p) j)) es
    releasedAt p i = ∃ j, G.zavail (Run service t x i).1.2
      (G.Q.zeros (packets p (siteZeros p) j)).1 = true

For each i with deletedAt p i and no earlier deletion prove

    FirstAsk p (releasedAt p i)
      (InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) i).

For any fixed query q, induction on i proves that no earlier Ask of q
implies an empty cache lookup in Run at i. The initial history is empty.
A done step preserves it. An issue adds a nonread event. An ask adds
a read of a different query, since equality would give the prohibited
Ask at the immediately preceding index. This proves freshness for the
chosen j without needing an extra trace field. The operand equality is
the first projection of the locator identity. Unavailability of the
first operand follows by inserting j into releasedAt if it is available.
Apply FirstAsk.seen with the actual history and continuation. In
particular the chosen packet may be any of the five nonces. This
implication is independent of Clear, so it also applies to a prefix
in which a deleted cell really is queried.

## Service walk on the destination

Use CappedWriter.Trial w from 0e6085813. Its programs are machinePrograms
SignerLog.sub. The tree is the compiled underCap adversary with 3115008
star queries before each sign. For marked places M, an injection
place : M → P, their real sign indices atSign : M → Fin w.N, and a
middle decoder md,hid,loc, define trialService : ServiceData M w.N
as follows. All observations use this one destination Run.

* Star, IsSign and Mid are the three predicates on Run. The decoder
  sends Marker.middlePlace through the partial inverse of place. A hit
  means the middle place is some (place p).
* Agreement is w.Agree, the full real and service states including
  releases. Fresh means an ask with an empty cache. Input is w.E or
  a fresh Gen query. The latter disjunct is needed because the
  destination need not itself be Clear.

Here are the exact local inferences for ServiceInputs. For any u below
the selected sign with agreement, an earlier active issue and a prepared
panel give agreement at u+1. Use Trial.reply on that invocation and
physicalBootGoal, then sign_step. On a fresh ask with no input, use
Coupled at the destination to identify its answer. This holds for the
actual grid by coupled_gridP. On any other nonsign a difference would
give a fresh ask by diff_done and diff_ask. At zero the states are
definitionally identical. For a middle hit, split middlePlace on Mid.
The negative branch is impossible. Injectivity identifies the decoded
mark in the positive branch.

If agreement holds through the chosen real sign, the service is at the
same sign. Apply pad_room at that service index and put b = j-(i-3115008)
for each index of the preceding block. IsSign and Star are disjoint by
the raw node constructors. Equal indices give equal numbers of previous
issues on the one real history. Use this number as the first ordinal.

For the record part, the tests before and after must come from the
same isolated program. A clear left observation rules out the first.
The input classification splits at the marked middle cell, with the
remaining event evaluated on the right record. RecordRun.agree then
rules out that alternative. Activity, physical panel preparation, the
chosen sign indices and the identification of the nonmiddle tests with
the isolated observations require separate proofs. In particular a
global Clear assumption at the destination would be invalid here.

## Physical sign ordinals

For a Trial w let realOrdinal w i count issue events in the history of
the real walk at i. Prove

    realSign w i → realOrdinal w i < 2^40
    i < j → realSign w i → realOrdinal w i < realOrdinal w j.

The compiled underCap tree is Safe at 2^40 by under_safe. Padding
preserves Safe. At every real step there is a residual allowance l
with realOrdinal w i + l = 2^40 and the current raw tree Safe at l.
The initial history is empty. A done node leaves the assertion
unchanged, an ask adds no issue and Safe holds for the actual answer.
At a sign the zero allowance contradicts Safe. The successor case adds
one issue and passes the predecessor allowance to the actual child.
Thus the issue count is nondecreasing and increases strictly after
a sign. No success or usability hypothesis is used.

Consequently the first ordinal component identifies a unique sign
index on a fixed destination, even if the same message is repeated.
The sign step itself is excluded from the count, including when the
execution ends immediately after that step.

## Stop at the first payment, before testing the upper stages

One can weaken the first launch further. A payment at p already
fixes the selected place. Charge the first such payment, even when
a later upper test in that visit rejects. All prior visits in that
sign were elsewhere. All prior signs were active since the earliest
payment is no later than the witnessing issue. Earlier grants cannot
come from p, since issuance at p would require a payment there.

For two completions of the same PM fibre, prove equality of the full
top scan, salt and digest answer at every upward index. Indeed the
deleted Atom has first word incompatible with KeyWord by Fields.not_key.
Apply qall_root_layer and word_scan. The salt seed has no classified
row by seed_row. With this seed fixed the stream query is identical
and has tag 3, excluded by Fields.unframed. Thus its answer agrees.

Define payments sk m h mark fuel i j fs as a chronological list.
Return [] at zero fuel or outside Active i j. Otherwise selectPhys
using answer at i. For a skip recurse at i+1 with one less fuel.
For a selection q, prepend q and stop on success, or recurse at i+1,
j+1 after prepending (q,failure stage) to fs. Use TargetStages.visit
with the actual saltAt and answer. Define signPayments by taking the
mark of the returned top pair, or [] on a miss, starting at zero
counters with 2^25 fuel.

If p occurs on the old list, there is a k with j+k < 15 and entry k
equal to p in both lists. Induct on fuel. Inactive or empty lists
cannot contain p. A skip invokes induction unchanged. At a selection
of p take zero using Active. Otherwise otherVisit gives the same
outcome, including the stage of a failure. Success contradicts
membership. In the failure case apply induction on the identical
history extension and add one to the index. This proves a common
Fin 15 payment slot for signPayments. It requires no assertion about
the outcome at p or about success on the second completion.

## LaunchInputs for the real public sessions

Let w be the clear witness and v the destination trial at the same
seed and compiled tree. Require the two hashes to be the extensions
of the paired PM tables and take their deleted tuple from that fibre.
Choose a real sign at stop, with w.Agree stop, stop < w.N, and p in
signPayments for its message. For earlier real signs the physical
read obligation is that their queryList contains no deleted query.
This is needed for internal sign reads only. For public reads require
the quarter layout and genuine zeros on the witness schema, together
with absence of first-operand releases before stop.

Use the session projection of the two real walks as path. Release bits
need not agree across copies. The boolean selects w or v. The initial
sessions agree by the shared raw tree. The predicate deleted is
deletedAt on the witness service. At each step strictly before stop,
prefix_agree identifies the witness real session with that Run session.
The done case does nothing. For an ask, a deleted query would give
deletedAt at this very index, so Fibre.off gives the same answer.
For a sign apply covered to its actual earlier queryList with Fibre.off.
In both cases the same answer gives the same continuation and event.

Define the destination relation Stamp on ordinal pairs and places
by existence of a real sign with that first ordinal, whose message
has that place at the second ordinal in signPayments. Two witnesses
have the same time by signBefore, then the same message by injection
of Raw.sign, then the same place by equality of list lookups. Thus
atCall can use classical choice on this relation restricted to the
marked subtype, returning none when the relation has no witness.

Use the real issue count on w for the first ordinal and commonSlot
for the second. At stop, session equality gives the same sign and
the same prior issue count on v. The common slot proves Stamp and
hence payment. This establishes LaunchInputs using schemaFirst and
the witness Clear. The construction does not require that v itself
be usable, Clear or terminal. The resulting real sign and ordinal
identities on v also supply node and number for trialInputs.

## Coupling on worker 2's installed Draw

For a usable copy of CappedGrid.Draw (99fe67f4f3), let H be Draw.oracle
and h the empty-cache extension of Draw.lastTable. The trial uses h.
The two agree on D by the usable branch of lastTable. They need not
agree outside D.

Take an extra finite domain for a compiled raw tree t and key sk.
At done use the empty set. At ask include the query and the union of
the children's domains over all 256-bit replies. At sign include the
footprint of the installed signing program at that key and message
and the union of all children's domains over optional signatures.
This construction includes padding asks. The union is finite since
the replies at both kinds of node have finite types. It may be
included in the extra argument to Sampling.scope before sampling.

If this domain lies in D, simultaneous induction on the public step
proves that the real walks with H and h have identical full states and
that the residual raw domain remains covered. At a sign use
eval_on_footprint to identify the result. For an ask use membership
of the query and pass to the actual child. The release update uses
the same prior state. This works without any agreement with Run.

At a trial identified with the usable draw's key, service, padded
tree, labels and input event, apply coupled_gridP using Draw.hd and
Draw.hk. Transport the agreement premise to the full oracle by the
walk equality. The current request lies in the residual domain, so
its answer transfers back as well. This gives the Coupled argument
to trialInputs. The QData layout, release via Grant and prior panel
preparation are separate inputs. In particular Ordinary.gateAtKey
copies Q and zavail from Ordinary without fixing them.

## Active signs and the marker count

At each marked place take the witness copy with Trial.First iStar p,
Clear and the same retained projection. The chosen stop satisfies
stop ≤ iStar. Let u < stop be a sign on the agreeing destination.
Transfer its session to the witness by transferred. The witness agrees
with its own service through stop, so this is a witness service sign
at u. First makes it active. The earlier sign queryList exclusion and
covered give the same installed signature byte for byte. To obtain
activity at the destination, the only remaining mask condition is
preservation of the kept status of that earlier signature. No condition
is needed on the signature issued at iStar. For the other service inputs
use the destination sign and issue number from reachedSign and
reachedNumber. The grid has a common public limit, so stop fits on both
copies.

For an observation supplied by a fixed test on an isolated computation,
use isolatedTests at the same PM fibre. Its before predicate reduces
to the test of the old evaluation, and after to the test of the new
evaluation, by eliminating the option equality. In particular these
predicates cannot be chosen separately according to a stopping proof.

For a usable copy, onBound now pays 119808 per marked place from the
actual starCount and middleCount. Rewrite cardinalities via Marker.count
and remove the True guard. For an unusable copy apply offBound to
publicLaunch.real. Apply grid_slots and places_card to obtain hK with
zero service charges off the usable set. The pointwise proof permits a
different trial type at each copy and uses the actual w.N at that copy.
Only OnDraw at usable copies is needed to relate this to the grid N.

## Grant input from the clear trial

For w.First j p and any i ≤ j prove

    ∀ m v, Event.issue m v ∈ (Run w.p w.tree w.x i).1.2 →
      ∃ sig, v = some sig ∧ w.kept (w.place m sig) ∧ w.place m sig ≠ p.

First, p is not kept. Otherwise the signature and real sign result
in AtPlace would give Active j. Any other decomposition of the sign
node at j uses the same message by injectivity. Next apply first_issue
using agreement through i, inherited from First. It locates a sign
at u < i with real reply v. This index is strictly below j even if
i = j, so First gives Active u. Apply activity to this occurrence.
The real result identifies v with the kept signature, whose place
therefore differs from p. This argument also excludes empty replies
and applies to repeated messages. It is independent of the gate layout
and precedes the proof of QuarterGate.hidden.

## Choosing the source and the stop

Write Z for the grid, table z for destination at index z, and base z
for the first component of the index equivalence. At z and a marked p,
choose y with issue p y and projection p y = projection p z. The latter
equality unfolds to retain at base y and base z with deepAtPlace p.
It supplies Fibre directly, including its two tables. Equality of the
first projections gives base y = base z. Thus if the key and raw tree
factor through base, both are shared. The zeros on this fibre are
compute applied to the deep coordinates of table y by compute_deep.

Let issue p y mean that the trial at y is clear and has First j p
for some j. Use the following two physical sign implications, stated
only on this prefix.

* At j the signature in AtPlace pays its place in signPayments.
* For i < j and a real sign at i, any internal query in the deleted
  cells of p implies membership of p in that sign's signPayments.

The first implication and agreement at j exhibit a real sign paying p.
Choose the least time of a real sign paying p by Nat.find. It is at
most j, so inherits agreement and is strictly within the trial length.
Use the witnessing message and membership at that time. At every
earlier sign, the second implication would contradict minimality.
These are all fields of VisitWitness. Keep the inequality to j and
First as accompanying evidence for noPriorIssue and priorActive.
Equal trial lengths transport the room inequality to the new trial.
This construction allows multiple source copies, repeated payments
and multiple rejected visits within a sign.

## Installed place comparison

For mark t, word a and place p, prove

    Digest.pick t a = some p →
      (Draw2754P.read point2752 a.toFin).1 = p.

The point is essential. At a point with T = 0, every read has
the default place, even if the word encodes a different place under
the installed layout and t is the constant matching token. Such a
word exists by applying the inverse of Digest.layout at that packet.

On the installed point both acceptance tests have the same limbs
and cutoff 5713 · 75723. The initial two 512-way indices coincide
by projection from lo. For the remaining coordinates let (x,y,k)
be the joined triple of sizes 4992, 2160 and 5713 after removing the
token. Digest.layout recombines (k mod 29, y) then x by two inverse
takeLow operations. This produces the rectangle index

    x + 4992 · (y + 2160 · (k mod 29))
      = (k mod 29) · 10782720 + y · 4992 + x.

The right hand side is exactly MapP.flatten. Both apply Alias29.point
at this index. Equality of both rectangle coordinates follows by
congruence and Fin.ext. Remove the two failed branches of pick using
the given some equality. Thus the place used by Trial at a selected
message word is fixed without assuming agreement of layout functions.

## Removing the seed and place side conditions

Let a be the visit at p with equal reader points. For every message
and signature the salt query has first word 3. Every deleted cell has
a first word different from 3 by Atom.fields.unframed. Thus a.hashEq
identifies both salt answers and both Trial.place projections. The
first inactive place is unkept on the old trial. Any kept earlier reply
therefore has place r distinct from p. It suffices to give the old and
new kept tests at r by the same isolated evaluation away from p.
Observation.unchanged at index zero then gives KeepEarlier. The same
argument works for a conjunction of tests on the four addresses of r.

At an agreeing index u before a.stop, use transferred, the old prefix
agreement and the new agreement. Both Run projections to the public
node and event list are equal. If seedAt holds on the new run, transport
the ask with its continuation and history to the old run, supplying
the old release state. The cache miss is unchanged and Gen holds by
the shared seed. Then gen_list contradicts the old Clear. Hence the
only observation still needed for PriorData.observe is for an actual
new E u away from the middle marker. In the old direction identification
of the observed test with an old E u suffices. No classification of
new seed events by an oracle computation is required.

## Active writer interface

The retained machine proof uses the actual initial ScanB and a bank
invariant. Quantifying over arbitrary Ready witnesses in Prepared
loses both data. Use the pointwise consequence of the writer at
the actual earlier sign instead. Its type for each mark q is

    ∀ u < (h q).stop, w.Agree u → w.Active u →
      IsSign w.p w.tree w.x u → w.Agree (u+1).

Supply activity from priorActive before invoking the writer. A
banked proof need only apply replyB to the real successful signature,
then sign_step and trialNext. The original trialWriter still gives
the same conclusion whenever the stronger Prepared proof is available.
All other fields of ServiceInputs and both counting steps are unchanged.

## One projection for both population inequalities

Take base z = (idx z).1 and table z = destination a F ψ sd cover r idx z.
Then keptProjection is definitionally the projection in physicalIssue.
Let I o i j be (trial (o,i,j)).I. The implication from I to existence
of a clearIssue is just the definition of Trial.I. Use physicalIssue
with this implication and the active-tuple, exceptional-set and good-map
estimates. Rewrite both cardinals of Half to 2^128. Apply runCharge with
the same base, table and clearIssue. The very same function Kc, namely
places of this projection with marked clearIssue, witnesses both hI and
hK in ReaderPopulationGates2752. This step supplies no independent
bounds on rare, goodMap or the middle count.

## Usability and the banked payment induction

Define the trial event at every unusable row to be constantly true.
If a.old = trial y, then a.time and a.clear rule out an unusable y.
In fact, apply a.clear.2.2 to the index a.stop. This applies also
when the target is unusable. It places no constraint on usable events.

Fix the installed point, a successful sign, its actual root pair
and BootProof.Returned. The latter two premises are precisely top and
boot of InstalledAt. No payload or service comparison is needed.
Use from_result to get a terminal state T, its output and a halt.
Use arrivedBank at the root to start the induction with the real
arrival and ScanB at the empty history.

Induct on n with i + n = 2^25 at any arrived banked scan with
indices i,j and history fs. Show that the place read from T's
signature belongs to payments at this scan. Zero fuel contradicts
the active index. At positive fuel, dispatch_banked gives the new
arrival. On a skip, live_cut gives the next scan and the payment
list is unchanged. On a selection at q, package the actual Paid
and use paidSplit with the stored bank. A failed visit has a matching
inl (failedStage row) result. Use zero_banked and live_cut to reach
the next scan with precisely (q,failedStage row) consed on fs. Its
payments are the tail of the present list, so lift membership.

In the remaining case ReturnedOffer gives the arrival of the callback.
Apply from_offer to the terminal halt and obtain the actual output
salt saltAt i. Since i is active, Loop.nonce_index on the loaded
entry identifies the salt query with SaltWire.index i. The answer
thus equals the selected word. Apply read_pick at the two installed
parameters to selectPhys_some, obtaining q. It is the head of payments
regardless of the visit result. Finally rewrite the root evaluation
in signPayments. This proves PaySupport.issued without assuming any
scan trace, service preparation, or that a successful reply is kept.
The read implication still concerns the internal accesses of the
earlier signs and is separate.

The two boot premises above can be removed entirely. On a successful
reply from_result supplies a successful halt. If root returned none,
outerMiss would supply an arrival at 0x1010 with x10 zero. Peel this
arrival off the successful path and apply halt_post against the miss
path with empty postcondition. This is impossible. In the some case,
(topAgreement sk m h pair top).returned supplies exactly the tree and
Returned required by arrivedBank. Consequently for every trial at the
installed dimensions and every successful reply z to any m,

    w.place m z ∈ signPayments w.sk m w.h.

There is no clearance, key generation, or active-mask hypothesis here.

## A query predicate for composing actual prefixes

For a fixed hash, say that q recurs at s if for every N there is
fuel k ≥ N with q in queryList of execute im k s. This refers to
arbitrarily large fuel budgets for the same execution. It does not
require a second query occurrence. On a successful invocation,
calls_stable makes every real query recur, and halt_calls excludes
recurrence at a successful halt. Let Safe h p s t assert that every
recurring q at s with row2752 q = some (.leaf p) recurs at t.
This predicate composes by implication. A PrefixCalls with only
Away p queries gives Safe by choosing k ≥ N + prefixLength,
writing k as the sum of the remaining fuel and prefixLength and
eliminating the left list. It applies to Steps and the message call
of a scan, whose first word is 3. For that call it also suffices to
exclude the actual deleted packets, so one can equivalently fix an
individual q and require that q is absent from each prefix list.

For a stopped run U = selfRunUntil im stop n s, write (t,c) for
its evaluated result. For k ≥ n,

    queryList h (execute im k s) =
      queryList h U ++ queryList h (execute im (k - c.steps) t).

Indeed apply selfRunUntil_sim with continuation sending (v,d) to
execute im (k - d.steps) v and the constantly true result relation.
At every leaf of the simulation the continuation is the very same
program as the remaining physical execution. It simulates itself
by induction on the oracle program. Applying sim_calls and splitting
the bind proves the equality. Taking k ≥ N + n + c.steps proves that
a recurring q outside the stopped list recurs at t. In particular
Started.commonCalls gives the physical startup step. For a Prefix
and TracePrefix of the same length n, specialize both at zero
remaining fuel. If the trace omits q, the same implication holds.
The hash calls counted here are really the physical ones. A trace
available only on a different initial state needs a separate argument
to use it on this execution.

## Where an internal read can occur

Fix a deleted packet q of p. After startup carry the recurring-query
predicate along the induction used in bankPay. At ScanB call the
physical twelve preparation steps, the tag-3 hash and the reply
steps. The hash cannot be q by the first-word comparison. The two
ordinary blocks have empty prefix lists. Thus recurrence reaches the
post-dispatch state, whether the next branch is a skip or a visit.

For a failed visit, strengthen Back.zero_banked to keep recurrence
at its endpoint. The zero caller path, failure log write and the
slot guard with optional resume are each Steps and have empty query
lists. Use throughSteps three times. Keep the arrived proof alongside
the recurrence, so live_cut excludes the rejection endpoint by the
original successful halt.

At a selection equal to p, membership is immediate from the list
head. Otherwise the only extra physical premise needed is a split at
this selected visit. With q recurring at the paid entry, obtain a
FailedAt with the matching model failure and q recurring at the zero
caller, or a successful halt reached with q still recurring there.
The second alternative contradicts noHaltRead, so it suffices to
prove only the first conclusion under the recurring-query premise.
The split is existential to allow the actual path to choose the
endpoint. In particular it does not demand a permission theorem for
every possible witness of a weakened Arrived proposition.

Induct with the same n, i, j, fs, ScanB and arrival as bankPay.
For skips use the recursive result directly, for failures use cons
membership of the tail after rewriting the actual model failure.
Take the initial scan from arrivedBank, using honest_outputs on
Clear to give a successful reply, signRead to turn query membership
into recurrence, and throughStartup with that boot's Started proof.
The root cannot be absent as in issuedPay. Thus the only remaining
read premise concerns one physical payment with a different place.

## Lower heap queries on the physical path

For any x : Paid and launch, let l be one of HT2, HT1, HT0.
For a fixed Entry x d w l y u s prove there is a report t such that
Payment.Search x d w l y u s t holds and every recurring deleted
packet at s recurs at t. The quantifier over t comes before the
packet. Using only Search.aligned would lose the physical trace.

Use entry.commonBuild with the actual hash x.h. Retain both the
builder path and its TracePrefix with list qs. The setupSeek path has
empty list. Invoke together once at the physical initial heap after
setup, retaining its path and TracePrefix with list rs. The same
together witnesses supply both model comparisons for matchModels.
Consequently this particular report has all Search fields by the
same arithmetic and recordBounds as lowerReturnsOfRecords. On the
physical side, concatenate traces with lists qs, empty, rs. Both
nonempty lists satisfy heapAllowed for this place and layer. At
a deleted packet packetRow gives the leaf address. Permission would
identify it with a top, suffix or branch address by the three cases
of judgeIndex. Disjoint constructors exclude this. Apply throughTrace
to the three paths to obtain the assertion. No assumption that the
other place differs is needed in these three layers.

For the transition to the next layer retain this Search when using
Search.carry. The pre-entry reveal and the post-report path are
distinct from the heap computation. It suffices to supply their
query implications separately, only on actual incoming states and
successful handoffs. Iterate the three reports as in Payment.chain,
threading recurrence alongside Chain. At a zero use Zero.facts.
At three successes use RingCut.facts for the owner.

### Ordinary instructions around a successful search

For any Inside s, Steps Signer.image s n c t implies
Steps SignerLog.image s n c t. Induct on the steps. With a path
instruction the fetched opcode agrees by validated, and move carries
the link invariant (including the divider return). With a reveal
instruction, reveal_valid gives fetch agreement and Direct.move keeps
the next PC in revealWindows. An ecall contradicts ordinaryStep in
this second case. Thus the induction needs neither a stop nor an
endpoint condition.

Strengthen Search.pass so its continuation is ∃ z, HandedAt ... v z
together with recurrence at both v and z, given recurrence at t.
Use the very same witnesses from to_reveal_framed, Inputs.reveal
and Attached.advance. Prepend the three instructions of selected_both,
start the path invariant at the lower entry and apply the lemma.
Restart it in the reveal window at successPC and apply it to copy
followed by advance. Both transfers now use throughSteps directly.
Pass.transfer preserves the stronger continuation. For the next
entry choose this exact z by unpacking handedStep and applying
banksOfStep as in entryOfIncoming. This avoids any choice of a
second physical path with potentially different endpoints.

### Physical owner receipts

Strengthen the left prefix of receiptBudget h p P s t L R to
good h ownerStop (.leaf p) s u i. Keep the right proof and the two
cases of the receipt unchanged. This is a simultaneous invariant of
the existing induction, with no new assumption on the model.
Prepending two good runs uses goodTrans. In the selected case
prepend just the prefix projection to the path to the selected
callback. The budget inequalities and every rank decrease are
unchanged.

Here are the introduction cases that justify this strengthening.

* OwnerWalk needs the same good conclusion on the left as on the
  right. Both ordinary constructors have a left Steps proof ending
  outside the exit windows, hence the stopped prefix with empty
  trace by drySteps. In childPair and matchPair keep the singleton
  trace produced by the left entry lemma. The request equality is
  oriented from the right request to the left. Rewrite the permission
  of the right singleton by this equality. These cover the ordinary
  and joining transitions of the owner traversal.
* The miss return has two dry runs. Give each its empty list. In the
  offer case goodTotal is already used on both sides at the same
  address. Keep its first result in each of the failure, selection
  and continuation cases, projecting it only to split at selection.
* At the front, use the physical rowsTraced output at the original
  installed header. Concatenate with the empty list from seekHeaders.
  This applies both to the basic clear and the variant retaining a
  copied log. Keep the 33688579 bound and re-expose the old prefix
  projection for consumers. The model alone has an extra jump.

Thus from a RingCut with recurrence after its HT0 reveal, obtain
recurrence at the endpoint of the owner receipt whenever x.p ≠ p.
Indeed, Front.pre and the reveal prefix start at the same state,
have the same stop and length 359, so applying both at extra fuel
zero identifies the starts of the owner search. A deleted packet
has address leaf p by packetRow. Permission at leaf x.p implies
x.p = p by injectivity, a contradiction. Apply throughTrace.
The two resulting cases are FailedAt with recurrence or ReturnedOffer
with recurrence at the selected callback return. The latter still
requires a separate argument for the instructions after selection.

The initial and later tip appends are two further introductions of
OwnerWalk. Append.run and Append.runBorn return good runs in both
positions. Preserve the entire first witness instead of its prefix
projection. This covers the appends even when the caller subsequently
takes the miss branch.

### Elimination at the selected callback

For every ReturnedOffer x v t and every query q,
¬ recurs image x.h q t. Apply Selected.witness to the offer.
The TypedAt proof, with its profile and signature moved inside
the existential, gives Opening.Typed t. A5.packed now supplies
the physical Prefix, its TracePrefix with list [], and issued at
its endpoint. Unfold issued. The only true branch is a fetched
ECALL with register 5 equal to 1 and register 10 equal to zero,
exactly Issued.Halt. Recurrence passes over the empty list by
throughTrace and contradicts noHaltRead. This proof does not
depend on identifying the externally supplied halt.

Consequently readPaid at a distinct place can only give its
failure alternative. This constructs VisitRead for every CutCell,
and bankSupport constructs RunGrid.pay given just the installed
height and token count at each trial. First is unused in this
particular field.

### Common tree on a retained fibre

Correction to the common-base condition above, prompted by the
installed row construction. Fixing coins, secret key and raw words
alone does not in general fix the compiled tree. For example, let
the adversary branch on the public key. Hold the top result and
the first two finalization hashes fixed, and vary the last output
between 0 and 1 when this cell is free. The public key formula
pkSumOf + 5*(answer mod PK_MOD) gives two different public keys.
Hence the common condition is now indexed by p and assumes
keptProjection p y = keptProjection p z. This is exactly the
equality provided to sourceVisit. The base projection still gives
the seed and coins. No independence of the public key is needed.

Fibre.keygen states equality of the two actual machinePrograms
keygen evaluations for SignerLog.sub with the same secret key.
Instantiate KeygenTie.path_of_tie_at and Local.run on both hashes.
The model tree results agree by Fibre.top, so the narrowed pair
with fallback is common, even if the scan returns none. On this
pair Pk.root makes a merge call and repeats 0 and 1. Their classes
are pkMerge, pkRepeat0 and pkRepeat1 by the classifier. Each has
row different from leaf p. Fibre.off and packetRow identify the
first answers and hence the second inputs, then the second answers
and third inputs, then the final answers. The two pkRootOf results
are equal. If the trial stores the public key computed in this
way, compile and pad preserve equality given the same adversary,
coins and cap.

### Which fields must be replayed for the event

Use a view of a gate consisting of Δ, the quarter decoder and
zero fields, zavail, M, hid and the upper family. At a public
query q with history es let the local predicate be the disjunction

* deepAt Δ q = some c and miss Δ es c = some (μ, Δ.U μ)
* Q.decode q = some r and Q.Hit zavail es r
* q belongs to the upper cells and U.Hit es q
* loc q ≠ p and M.decode q = some r and M.Hit hid es r.

All unbound witnesses are existential. In particular the condition
loc q ≠ p guards only the middle case. No stored answer word or
currently visible release vector appears in this predicate.

The old gate is disjoint. For any fresh public ask at that gate,
the predicate implies InputEvent. The first case is the deep
disjunct. For the other three apply gateAt_of_decode at the actual
family index 0, 3 or 1. For index 3 the decoded cell is the subtype
of q with its membership proof. The family Hit fields ignore the
release vector, so this supplies OtherEvent at the actual release
vector without comparing it to the release vector on the new side.

Conversely, at a target input event, other_event_cases4 gives exactly
the quarter, middle and upper alternatives in addition to deep.
In the middle alternative use Marker.middle_identified on this ask.
If the marker is not p then loc q ≠ p. Thus the predicate holds at
the target whenever the marker is not p. This direction does not
require disjointness of the target families.

For the common test use the query and public history of the old
Run at i, checking cached = none. The source implication then uses
its own Run directly. For the target implication transfer only the
first projection of Run by prefix_agree, transferred and target
agreement, rebuilding the old Ask with the old second projection.
This suffices even if the two vectors of released labels differ.

To obtain a literal RecordRun, read a finite list of table cells
whose rows are not leaf p, returning the hash function equal to
their answers on the list and zero elsewhere. Induct on the list,
extending the returned function at its head. Every branch satisfies
QAll (Away p) and duplicate cells agree. Use isolatedRun on this
program. Evaluate the above predicate on fields reconstructed from
this restricted function, and test off-place activity on the same
record. The required installation equalities are local: deep decode,
miss and labels, quarter decode, zeros, labels and availability,
upper membership, chain, release and operands, and for queries away
from the middle marker p the middle decoder and the selected label
data. Equality of the full candidate answer arrays, the actual
signing function and the background hash would be too strong.

### Assembly on the installed draw

Use Installed.trial at the actual destination table with pk the
keygen evaluation (default zero), also on the complement of usable.
Assume base determines coins and both secret halves, the trial
sites are in D, and the installed tree is the trial compilation
on usable rows. The common condition follows from Fibre.keygen,
the pay condition from trialPoint and installedPay on all copies.
The same argument works for any trial with the indicated hash,
common property, point, onDraw and off identities.

For a marked witness at z choose y,j by AtSource. Source usability
is forced by Clear and the all-true event on unusable rows. Use
Traced at y, the secret at its base and the trial hash to form
quarterGate. Retain the equality of its G with the actual gate at
y: substitute the size equality in OnDraw, then the projection is
definitionally that gate. Choose this gate together with the source
index, usability, old trial equality and base equality. Choosing
only a QuarterGate would hide which gate's fields to replay.

Use a recipe indexed by base and marked place that computes the
view and the off-place retained flags from the finite snapshot.
The per-copy installation conditions compare the reconstructed
fields with the installed gate at that copy in both directions,
and require flag agreement only away from the marked place.
Instantiate at y and z, rewriting base y to base z. The source
implication uses reconstructed-to-installed, the target implication
installed-to-reconstructed. The fixed point identifies the two
trial parameters. Applying localFacts with these witnesses,
the actual draw, and one signer transition for every active node
constructs RunGrid.facts. In particular neither the recipe nor its
per-copy correctness statement needs the index of a previous visit
or a proof about the occurrence of an input event.

### Reconstructing the deep and quarter fields

For every p, the snapshot contains every deepQuery c and every
message query msg r m in D. Framed queries have no row because
the classifier returns framed and offerOf returns none. This
settles messages by frame_msg. For an unframed deep query the
low byte of word zero is 231 and the six-bit row in word one is
between 2 and 45. Indeed word one is the packed natural divided
by 2^64 modulo 2^64, and dividing it by 2^26 modulo 64 therefore
reads the field at offset 90. Use Bottom.row_field and the bounds
on the row. This gives deepPlace and thus deep_row_none.

On an attached usable gate whose installed table H keeps prescribed
cells, put h' = snapshot p D H. Recompute U (sampled sk h') h'.
The seed agreement follows from readSeed on each seedCell, and
on every nonseed genuine operand the answer agrees by readDeep.
Apply seed_congr and labels_eq, in this order, to identify all
deep labels. For availability first apply release_eq, then replace
the hashes in tickets using agreement at all framed messages.
This holds for every history with fixed profile and cap, since the
membership proof uses just the hash of the issued message with
its signature salt. The rebuilt layer therefore uses the same
kind, miss, deepAt and U. The rebuilt quarter family has identical
isQ, zeros, Z and release, even if its recorded answer is different.
Thus its Hit and decode are unchanged. No profile or cap agreement
is inferred from an arbitrary table: these are menu inputs.

### Replaying only the selected menu entries

Define packetPlace q to be the unique r-place if q is a ringQuery
whose header fits that place, and a fixed place otherwise. Ring
injectivity followed by fits_unique proves uniqueness. If
packetPlace q ≠ p, every ring encoding q that fits any place fits
a place different from p. For two menus agreeing on active flags
off p this transfers valid in both directions. The remaining
unary and half conditions are header tests. Thus kind agrees for
every such encoding. A successful middle decoder returns an
encoding with unary or half kind. The other decoder has this
witness, so cannot return none. Its chosen encoding is the same
by ring injectivity. Apply the reverse implication for the case
where only the second decoder returns some.

Once a ring is decoded, its nextSlot and both child slots have
the same position as the ring itself. Require the same selected
index at each relevant slot of a different place, and equality
of val, E and hidden for the index obtained by getD dummy there.
For unary, if the selector is some j then getD gives j. For half
the two selectors are exactly these getD indices. Thus SameSlot
holds with no condition on the source or answer lists. In particular
repainting the candidate words cannot change this test.

For upper cells, the earlier cells equality in SameFields can be
weakened. Hit implies chain. Every installed upper family includes
all chain cells irrespective of its keep flags, by the left
disjunct of UpperSet.mem. Require availability and both operands
only on these cells. The decoded chain tag itself is a fixed
function of the query. This also covers the additional finalizer
cells in SignedRow.compiled without any equality of keep flags.

The recipe builds a menu from base, p and snapshot. It uses
sampled secret at the snapshot, and the menu's layer, quarter,
release, middle, hidden and upper fields. For the physical menu
use Attached plus the actual middle, hidden and upper projections.
The saved-label and saved-release proofs give the first three
components using common point, profile and cap. The selected-slot
and upper tests above give the rest. Apply the equalities in both
directions to obtain Recorded, with the off-place active condition
also giving its flag field by trialKept.

### From pairwise cache locality to the grid

For usable copies y,z write r(y),r(z) for the original signed rows
at their inverse-link indices. Assume that if base y = base z and
the two final trial hashes agree on q in D away from p, then
MenuMatch p holds from r(y).menu to r(z).menu. This is a condition
on the cache before compilation. Compilation changes only tree,
keep and fixed. The chain predicate ignores keep and all the
projections in MenuMatch are unchanged.

Fix a usable copy w. At b,p,H choose any usable z with base z = b
and snapshot p D of its trial hash equal to H. Return the original
menu at z if there is such a z, and the original menu at w otherwise.
At the observation of y the set contains y, so the chosen z has
the same base and snapshot as y. Evaluation at each q in D away
from p gives the required hash agreement. Pairwise locality now
gives MenuRows. In particular the construction does not require
that the masked hash itself be a possible complete execution.

If there is no usable w, assemble the grid directly. Its hash,
common, payment and source gate are the usual ones. Both the grid
witness and the local replay conclusion take a usable copy as
input, so follow by contradiction. This avoids requiring any
inhabitant of V or of the menu type in an empty population.

### Locality of the upper family

Use the operand decoder of ReaderPhysicalPlaces §3 on the three
wire words, reduced modulo 2^129. At a classified query of index k
use (allSched sk).tp k H, evaluated at the final trial hash H,
as chainPacket. Elsewhere use q itself. The release rule may be
any fixed function of base, history and query. This is the locality
claim only. Identification of this rule with actual grant decisions
is a separate obligation.

Every query in allTrees sk lies in G2752. Indeed cls_step gives
a successful classification, which by cases on the packet kind
requires wotsChain. Induct on remaining steps with st+n < width,
then on remaining chains with c+k ≤ chainsL. The starting width
is positive by its three cases. Coefficient refresh uses only
wirePrf calls, hence is also in G by classify_prf, seqM induction
and bind. Induct up the leaves with i+k ≤ htN, up the trees
with t+k ≤ treesL, then compose the four layers. These are
bounds on every possible run, with no assumptions on the words.

For any q in G2752 the frame and nonzero first-coordinate branches
of classifyQuery are impossible. Hence q is in Bank.book and hG
gives Away p q for every p. Off-place agreement on D containing
Bank.book therefore suffices for the hashes to agree throughout
allTrees sk. Induction on the oracle computation now identifies
queryList, since both runs follow the same answer branch at every
step. Apply allSched_tp and the definition of kth. For two rows
with the same base the secret is the same, so chainPacket agrees
on every query. Applying the fixed decoder and the common release
function proves UpperMatch before compilation.

### Transport of a pre-column upper packet

The preceding locality calculation at the trial hash alone does
not justify computing a pre-column family there. The family must
be fixed before the column exists. Use a reference secret (zero
in ReaderMeasureFamilies) and fix the unclassified responses by
the base, e.g. the normalized indexed coefficient installation.
For a hash x form mix b x, taking x on every classified query
and the common reference answers on unclassified queries.

The input invariant on the pre-column menu is that on classified
q its packet is UpperWalk.packet at the reference key and mix b h
where h is the ordinary table. Operand and release are functions
of the base. No agreement on the remaining menu fields is needed.

Let L be queryList of allTrees on mix b h. On any classified q
in L with cls q = some k, filter L by successful classification
and locate q at some index j of the filtered list. By ordered_get
and good_all the class at this position is j, hence j=k. Thus
allSched_tp returns q at k. The input invariant implies q is its
own chainPacket, so U.Presc holds. This query belongs to D by
the bank bound. Applying upperRead to the attached gate and
Keeps gives H q = h q at the final hash. On unclassified queries
both mixed tables use the same reference answers. Induct on the
program using only agreement on L, first identifying the head
and then following the same branch. This identifies the mixed
query lists and therefore every selected chainPacket.

Finally for two usable trials with the same base and off-place
hashes, mix b H and mix b H' agree on all cells. On classified
queries this follows from common support and hG, on unclassified
queries it is by construction. Compose the two transports. This
gives UpperMatch with no condition on off-trace chain answers
of the ordinary tables. It does not select a middle menu or
infer the input invariant from unrestricted rows.

### Composition with ReaderPhysicalSupplier2752

Take the cache and hidden predicate at the original Member. Take
profile and cap at the base. Require Supplier.Supplied at every
usable row's cacheMenu and Supplier.Agrees at each other place
for two usable rows of equal base and off-place trial answers.
Call this pair of requirements CacheEvidence. The extracted cache
and its selected value are supplied by the run, never chosen
by the reconstruction proof.

Given UpperRows, use upperLocal on those two rows. Rewrite the
second profile and cap along the base equality. The two points
are both point2752 by construction. Apply Supplied.matchOf to
the two witnesses, point equality, Agrees and UpperMatch. This
gives CacheLocal. Then menuOfCache gives MenuRows whenever there
is a usable row. Applying cacheGrid directly covers the empty
case too. These implications leave the physical extraction of
CacheEvidence and the ordinary upper origin explicit.

### Factoring out the choice proof

For a type X of copies with usable subset U, base b, observation
s(p,x), value v(x) defined on U and arbitrary relation R(p), suppose
v(y) and v(z) are related in that order whenever both are usable
with equal bases and observations. For each triple (a,p,h) there
is a value t related on the right to every v(y) with b(y)=a and
s(p,y)=h. If the fibre is inhabited, use v(z) for any witness and
apply the premise. Otherwise take v(w) for the fixed usable w and
eliminate the impossible y. Choose t as a function of the triple.
This version avoids dependent selection of a subtype in the large
signed row expression. No equivalence laws on R are used.

In menuOfCache take R to be MenuMatch and s the masked trial hash.
Evaluating equality of s at a query in D away from p gives precisely
the locality premise. Convert the left value from the ordinary menu
to the compiled menu as above, using the same six projections.

### Recovering the upper origin from a measurement snapshot

For Snapshot u of ReaderMeasureFamilies2752, only u.raw is needed
from the base for the reference hash. Use key zero. At request
(seed128 0) a set the reference answer to scatter u.raw a, otherwise
zero. This is well defined by distinct. In u.placed the answer at
each such request is the same. Indeed cls_prfL gives none, hence
placed_off removes the placement. For the remaining installed hash
use Snapshot.gather_at followed by injectivity of gather.

Strengthen support of allTrees sk to the following disjunction on
each query. Either it is classified, or it is request (seed128 sk) a
for some valid Address a. Each chain step is classified by cls_step
with the earlier bounds. In the refresh branch i < htN l implies
i/12 < (htN l + 11)/12 = nGrps l. The four cases of l identify
treesL l with trees at the corresponding Fin 4. Induct through seqM
with initial index j and length n satisfying j+n ≤ grpCalls l g.
Its head gives the final bounded call index for Address. Compose
through walkL, treeSeq and allTrees as in the support proof.

Now assume only that the pre-column chainPacket is u.packet, the
ordinary table h gives u.placed on actual physical chain cells,
and u.raw is the raw table of the base. On the query list for
u.placed, every classified q is physical by ordered_get as above,
so mix ref h agrees there. Each other query is an indexed request
by the strengthened support, and the preceding calculation gives
agreement there too. Therefore the query lists coincide. Applying
kth identifies the two packet maps. Together with the supplied
operand and release functions this yields UpperOrigin, without
repeating any assumption about the packet on the mixed hash.

## Counting the projected menu

The three remaining hypotheses of signedPopulation are activity,
rare and goodMap. Activity says every clear first inactive sign at p
causes a repeat in the full comparison lists for its actual tuple.
Rare bounds the number of exceptional destination copies by the
population divided by 2^1500. GoodMap bounds the fraction of
completions with a repeat on each remaining projected fibre by
119808 / 2^128. The PM law alone gives no activity implication.
For example take one successful place and a supplied cache with
success false and empty lists on every slot. Its active predicate
is false and there is no duplicate. Hence the extraction must
identify success at a winning place before using inactivity.

### The physical projection's atom count

For a 256-bit answer a write u for the low 121 bits, v for bits
121 through 127, t for bits 128 through 191, and w for bits 192
through 255. The actual menuDec is u + (t mod 131) times 2^121.
Use the label type Fin (131 times 2^121), with the same natural
value as menuDec. In one label fibre, map a to the triple
(v, t div 131, w). This is injective since the label recovers u
and t mod 131, and concatenating the four fields recovers a.
The second entry has fewer than (2^64+130) div 131 possible
indices or exactly this many. Thus an atom has at most

    B = 2^7 ((2^64+130) div 131) 2^64

preimages. Write m = B / 2^256. Exact integer multiplication gives
m ≤ (63/64) fee and (131 times 2^121) m ≤ 1 + 2^(-56).
Summing the atom bound on the label subset gives its cardinality
times B for the number of words mapping into it.

### Two fresh coordinates

For distinct i,j in Nonces p and tuple v, overwrite i,j with a,b.
On tuples times two words exchange those two old entries with a,b.
The operation is an involution by evaluating at i, j and elsewhere.
Thus for any event E, its number of tuples times the square of the
word count equals the sum over v of the number of pairs a,b making
E true after overwrite. In particular a bound on this inner count
uniform in v is a probability bound on E on the entire fibre.
On each fixed v, a quarter degree-seven equality costs at most m:
for each a, at most B values of b project to its label.

More generally let X,Y map the two words separately into an input
type I, at fixed v. Define u,w to be their fibre cardinalities
divided by the word count. Grouping first by X and then by Y gives
the exact fraction of pairs with X a ≠ Y b and g (X a) = g (Y b)
as offDiag u w g. Therefore an offDiag bound of fee for each v
suffices for every event implying this comparison after overwrite.
Opposite-site labels are fixed in this calculation only when their
two coordinates are untouched. There is no conditioning on earlier
tests or on membership in the success set.

### Finite pre-column formula

Take the base reference rawRef, key zero, upperOperand and the
base release rule. A snapshot menu uses u.packet, upperOperand
and this release. For each classified physical cell q take the
ordinary finite entry from u.reference at (u.moved q).val. This
formula reads the pre-placement table at a finite permuted address.
It suffices even if every other ordinary entry changes. Indeed step
and bank put q inside D, so extending the ordinary table preserves
that entry. By the definition of Chain.finite and placed_value this
is u.placed at q, and for q equal to the schedule's kth true packet
with k below total it is the distinguished word by all_placed.
Apply recover, then replace u.raw by the base coefficient table.
This proves UpperRows for the supplied row menus. No stability
condition on the mixed query list is required. Transport to the
last table remains the existing upperTransport argument.

The identify proof now applies Nat.mod_add_div at the three
splits (131, 2^121 and 2^128), reading the two parts of the
label by remainder and division. The standalone check of the
same field decomposition reduced profiled type checking from
135 ms to 50.9 ms, with peak RSS below 690 MB in both runs.
These measurements are for the isolated lemma only.
