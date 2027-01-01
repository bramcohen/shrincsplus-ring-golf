# Installed ordinary reader at 2752

## The two zeros and the strict grant

Work in Population.Nonce.Installed. For a physical position x, site i and
bit b put childZero x i b at position x, row 2, site Bottom.child i b
(with the input widened to Fin 2049), degree zero. Set locator x i to
the false and true children in that order. Bottom.row_two gives
2*i+b without wrap. This is the pair consumed by Bottom.fromDraw.

Use the digest point P₀ and the ordinary hash h on the tag-3 message
packet of each issued signature. Write tickets P₀ h es p for the set
of b such that some Event.issue m (some sig) belongs to es and

    Draw2754P.read P₀ (h (Issued.SplitSalt.ask m
      (Signer.IssueWire.wire.salt sig))).toFin = (p,b).

Here p has type FitsCert.P. There is no ticket at an empty reply.
For a profile k : P → Fin 3 and caps A : ℕ → ℕ, define
available P₀ h k A es l by deciding the proposition

    ∃ p, l.1 = widen (packed p) ∧ ∃ n,
      Grant (k p) (fun t : ↥(tickets P₀ h es p) => t.val) A n
        l.2.1.val l.2.2.1 l.2.2.2.val.

Thus release means membership at some finite closure stage. Every
release gives Mem by Grant.sound. Every Grant needs an inhabitant of
its ticket index type. Induct on n with all location fields generalized.
Zero is false. At a successor take the witness in either initial rule,
recurse on the old or higher degree in either propagation rule, and
recurse on the left premise in a join. This proves

    theorem grantTicket {H : Type} {k : Fin 3} {a : H → Ticket}
        {A : ℕ → ℕ} {n j e : ℕ} {i : Site}
        (g : Grant k a A n j i e) : Nonempty H

At the first inactive place use the following statement.

    theorem unavailable (w : Trial K) {p : P} {j i : ℕ}
        (first : w.First j p) (le : i ≤ j)
        (k : P → Fin 3) (A : ℕ → ℕ) (l : Loc)
        (pos : l.1 = widen (packed p)) :
        available w.P w.h k A (Run w.p w.tree w.x i).1.2 l ≠ true

Indeed position_inj identifies the existential place with p. The ticket
obtained above has an issue witness. noPriorIssue at i identifies the
issued signature and excludes p, contradicting the first projection
of its digest equality. Applying this to the left child at each packet
gives the hidden field, independently of the two input labels.

    theorem hidden (w : Trial K) (G : ReaderGateP CappedWriter.size K V)
        (d : Tp w.N) (service : w.p = (schema G.Δ).service d)
        (k : P → Fin 3) (A : ℕ → ℕ)
        (rel : G.zavail = available w.P w.h k A)
        (layout : ∀ r : Ring, isQuarter r → G.Q.zeros r = locator r.p r.site)
        {p : P} {j i : ℕ} (first : w.First j p) (le : i ≤ j) (z : Zeros p) :
        ¬ releasedAt G w.x w.tree d p z i

For use on a refilled gate, equality of the two hashes on tag-3
packets alone suffices to transport available. Prove equality of the
ticket sets by extensionality, then rewrite the dependent Grant index.
The earlier signing service still needs the relation of these digest
answers to successful panel openings to transport releases to the
final gathered set. This lemma addresses the strict past at the mark.

ReaderInstalledGrant2752 transcribes the locator, ticket predicate,
closure and exclusion up to the first inactive sign.

## Genuine seed installation and ordinary deep recursion

The stronger physical interpretation of Background.template is false
for unrestricted ordinary arrays. Take one row-45 degree-35 location,
and two secret high halves 0 and 1. Give the corresponding two seed
packets, with second operand zero, replies 0 and 1 in the ordinary
array. The packet byte is 231 while request has byte 1. Ordinary.off
therefore preserves each reply in both columns. At the matching column
the seed is genuine, so refill also preserves it. A common U at this
location cannot equal both low words. This does not contradict Place,
which only prescribes the nonseed deep packets. Use the genuine seed
override of SignLogInstalledGridSource2752 at installation. Keep the
full seed reply S : Loc → BitVec 256 fixed across columns.

For ordinary h : Hash use proto u : Deep CappedWriter.size Empty with
siteOK everywhere and labels u. Its remaining fields are irrelevant
to kind and gen. Write form l = kind (proto (fun _ => 0)) l. Define

    height l = 36 * (45 - l.2.1.val) + (35 - l.2.2.2.val)
    operands u l = gen (proto u) l
    packet u l = deepQuery (l, operands u l)

The exact decrease statements are

    theorem unary_lt {l a : Loc} (e : form l = .unary a) :
        height a < height l
    theorem pair_lt {l a b : Loc} (e : form l = .pair a b) :
        height a < height l ∧ height b < height l

Unfold kind. In a unary branch the row is unchanged and the degree
grows by one below its cap, which is at most 35. In a pair branch
the row grows by one below 45 and the new degrees are zero. Thus
the row term decreases by 36 and at most 35 is added back.

Set reply S h u l to S l for a seed, zero for out, and h (packet u l)
otherwise. Compute U S h by well-founded recursion on height. The
functional uses the already computed labels on strictly smaller
locations and zero elsewhere. By the two inequalities and the
definition of gen this truncation preserves both operands. Hence

    theorem unfoldU (S : Loc → BitVec 256) (h : Hash) (l : Loc) :
        U S h l = ReaderService.Account.deepOperand l
          (reply S h (U S h) l).toFin

This uses firstWord at a seed, guardWord on its immediate unary
parent and the ordinary encoded projection otherwise. In particular
the recursive labels are the results of the actual nonseed lookups.
Set base S h to proto (U S h) with bg := h and D l _ :=
reply S h (U S h) l. Then

    theorem prescribed (S : Loc → BitVec 256) (h : Hash) :
        Prescribed (base S h) h

by prescribed_canon, since the only two exceptional branches are
excluded by its premises. Changing avail, sign, grant or other does
not affect this proof.

The useful asymmetric locality statement is

    theorem labels_eq (S : Loc → BitVec 256) (h g : Hash)
        (same : ∀ l, form l ≠ .out → form l ≠ .seed →
          h (packet (U S h) l) = g (packet (U S h) l)) :
        U S h = U S g

Use well-founded induction on the same height. At every location
the operands agree by the induction hypotheses on children. For a
seed or an invalid location the reply is constant. Otherwise apply
same at the old packet and rewrite by equality of operands. Project
both sides using unfoldU. This argument never asks for agreement on
a discarded packet and therefore survives adaptive choice of its
address.

ReaderInstalledDeep2752 gives the recursion, the ordinary Prescribed
proof, and invariance of U under edits outside the genuine reads.

## The earlier active sign

Use the banked service of R9aPaymentPanel2752. The unbanked
Prepared interface quantifies over every ready scan and the payments
premise only exposes ScanAt. The banked payment induction uses ScanB
with the extra bank invariant. Keeping the actual initial scan from
the installed boot avoids any claim that an arbitrary ScanAt implies
that invariant. The required observation for the nonce proof is the
successor equality at one sign, so only this instance is needed.

    theorem trialWriterB (w : Trial K) (b : PanelData w) {u : ℕ}
        (ag : w.Agree u) (active : w.Active u)
        (panel : ∀ m k es rel, Run w.p w.tree w.x u = ((Raw.sign m k,es),rel) →
          ∃ pair tree, ∃ d : w.InstalledAt b m pair tree,
            w.FieldsAtReturn b es m rel d.plan)
        (sign : IsSign w.p w.tree w.x u) : w.Agree (u+1)

Decompose sign once and use that exact node in active and panel.
The installation gives the actual top and boot, retained witnesses,
and digest scan cells. The fields concern precisely its plan. Apply
preparedB, which obtains the banked first scan from this boot and
uses the failed or returned alternative for each paid visit. Apply
replyB with physicalBootGoal to the successful retained signature
from active. Its result identifies the panel reply with some z,
and the symmetric honest output identifies this with the sign
machine reply. Apply sign_step and trialNext at u. No clear
hypothesis about a later portion of the trial enters this argument.
The displayed panel witnesses remain required at the earlier sign.

ReaderInstalledWriter2752 supplies trialWriterB at one sign. The
corresponding whole-trial consumer is Trial.splitB in R9aPaymentReply2752.

## Ordinary four-family record

Inputs for each eligible row are its ordinary word array extended to
a hash h, seed replies S, the digest point, profile and cap functions,
the active predicate, examined nonce predicate and Physical.Examined
middle visit lists, hidden-variable test, recorded domain predicate,
upper chain packet and operand maps, fixed and retained upper domains,
upper release test, and signing payload on history and message.
These inputs describe the physical execution. No gate, placement,
family disjointness or prescribed-word proof is an input.

For any middle record M replace each candidate c at r by

    paint h M r c := (c.1, if M.Match r c then h (ringQuery r) else 0).

Write middle h M for this list map with all other fields unchanged.
An unmatched candidate cannot be selected and needs no table read.
The precise transport statements are

    theorem varSel (v : VarSel M) : VarSel (middle h M)
    theorem fixedIn (v : FixedIn M) : FixedIn (middle h M)
    theorem uniqueM (v : UniqueM M) : UniqueM (middle h M)
    theorem candWord : CandWord (middle h M) h

For each list membership take a preimage under paint. Source lists,
source values, kind and selection are unchanged. Thus the first two
follow by applying the old implications, ValOut is unchanged, and
any two matching images have matching preimages. Apply uniqueness
to these preimages then congruence of paint. The true branch of
paint gives the last statement. Apply this to Examined.data active.

Set Q.isQ to isQuarter, zeros to locator on position and site, and Z
to U S h. Require the examined nonce at each fitting active place,
which includes all five nonces when inactive by fits_unique. Use
the release test available for deep and Q. Take recordedData on the
residual owner cells and upperData on actualUpper. Test a live chain
by equality with its physical packet. Applying the operand function
to this equality proves PhysLive. Every quarter, recorded, or upper
word is h on its actual encoding. With these definitions, for
d : Menu V containing the listed physical data, obtain

    def Menu.ordinary (d : Menu V) (S : Loc → BitVec 256) (h : Hash) :
        Ordinary CappedWriter.size Empty V
    theorem Menu.disjoint (d : Menu V) (S : Loc → BitVec 256) (h : Hash) :
        FamDisj (d.ordinary S h).families

Use base with the stated availability, gateOther on these families
and h, and the signing payload. Empty has no tape coordinate.
Prescribed is unchanged. Apply tableword4 to the three definitional
word equalities and candWord. The quarter and middle decoders only
use isQ and kind, so Physical.separate remains applicable. The other
three separations are no_decode, no_ring and apart. Thus fams4_disj
applies. For each usable row take h = extend D ∅ u.val.2.2.1, giving
the agreement field by evaluation on D. This constructs recordAt.
The genuine overrides and capacity proof belong to the subsequent
column placement, as explained in §2.

ReaderInstalledMiddle2752 proves transport of the examined-list laws
and the word equality at each matching candidate.

ReaderInstalledOrdinary2752 constructs Menu.ordinary and proves
disjointness on the physical domains.

## Column source and projection to the old visit

Define a physical Row V by menu : Menu V, seed : Loc → BitVec 256,
salt : Message → BitVec 256 and tree : Raw CappedWriter.size Bool.
For rows : Member F T a D R → Row V take

    def source (rows : Member F T a D R → Row V) :
        GenuineSource F T a D R Empty V

with recordAt u = (rows u).menu.ordinary (rows u).seed
(extend D ∅ u.val.2.2.1), the same seed in seedAt, the same salt
and tree, and labels by empty elimination. The ordinary background
is definitionally the extension. No agreement of ordinary background
with genuine seed replies is asserted.

Use a cell description with menu, seed S and hash h. For gate G
at secret sk require equality of its Δ, Q, zavail and families with
those of this ordinary record, G.sk = sk and

    ∀ q, Gen sk q → ∀ c, deepAt G.Δ q = some c → c.2.2.val = 0 →
      G.T q = S c.1.

Call these properties Attached. On the installedGate all equalities
are reflexive and the seed clause is installed_seed. Through fullGate
use fullGate_genuine. Hence for the expanded template they hold on
the member given by the first projection of the inverse link.
This packages exactly the facts consumed at the old source visit.

ReaderInstalledSource2752 constructs the recordAt function and proves
attachedExpanded on every usable column after the full refill.

## Read the zeros from the destination

Work with Attached d S h sk G. Require that D contains every
deepQuery c and every tag-3 message query. These are the extra
blocks of SignLogInstalledGridSource2752. Write

    seedCell (sk : SecretKey) (l : Loc) : DCell :=
      (l, ⟨sk.toNat / 2^128, by have := sk.isLt; omega⟩, 0)

For any Δ the decoder satisfies

    theorem decode (Δ : Deep CappedWriter.size Empty) (c : DCell)
        (ok : kind Δ c.1 ≠ .out) : deepAt Δ (deepQuery c) = some c

The natural value of the encoded word is cellVal c by the packet
bound. The decoder has c as a witness. Any choice has the same packet.
Bottom.packet_indices_eq recovers all location indices. After these
are identified, equality of y + 2^129 x follows by cancellation.
Both y fields are below 2^129, so both operands agree. For a seed
location its row and degree are 45 and 35 by kind. Therefore

    theorem seed_gen (sk : SecretKey) (l : Loc) (seed : form l = .seed) :
        Gen sk (deepQuery (seedCell sk l))

Byte 231 excludes Salt and Coef. Bottom follows from the recovered
indices. Division of the packet by 2^383 yields the high half of sk,
since the second operand is zero and the lower header lies below it.

Let H be a destination hash agreeing with G.T outside
freeP G.fams G.Δ G.sk on D. Then

    theorem readSeed (l : Loc) (seed : form l = .seed) :
        H (deepQuery (seedCell sk l)) = S l
    theorem readDeep (l : Loc) (ok : form l ≠ .out) (ns : form l ≠ .seed) :
        H (packet (U S h) l) = h (packet (U S h) l)

The first follows by Gen, decode and Attached.seeds. For the second,
decode with operands gen. Neither FreeDeep alternative holds.
GateDisj excludes FreeGate. Use Prescribed at G and reduce reply
to the ordinary word. The same off-free comparison at a message
query gives H q = h q. Byte 3 excludes deep and both recorded and
upper cells by recorded_low and upper_low. Apply gate_none_low
and low_bg. Equality on all these messages transports tickets by
extensionality, and then available by rewriting the dependent type.

For OnDraw w B ω i j the off-free comparison with H = w.h holds
on D by the definition of lastTable. Rewrite layer and key by hd
and hk. At an address outside freeP the adaptive schedule cannot
have chosen that address by its inN field, so dest_same applies.

For f : DeepDomain D → BitVec 256 let deepHash f read f at each
query in this subtype and zero elsewhere. Define

    compute (secret : C → SecretKey) (p : P) (b : C)
        (f : DeepDomain D → BitVec 256) : Zeros p

by evaluating U with hash deepHash f and seed reply at l equal to
deepHash f (deepQuery (seedCell (secret b) l)), and reading the two
children at each site through locator. This uses only the retained
secret and deep replies. For secret b = sk and a table t with
extend D ∅ t = H, deepHash from its restriction agrees with H on
every encoded deep packet. Use labels_eq for the nonseed reads,
then apply the same induction with h fixed and seed arrays equal
on seed locations by readSeed. Thus

    deepAtPlace p (compute secret p) b t = siteZeros G locator p.

At an old visit on this draw, transport the suffix across w.N = N
and rewrite the service and event using OnDraw and hd. The quarter
shape, disjointness and layout follow by Attached. Use the displayed
equality at the source witness for zeros. For hidden apply §1 to
each i < stop ≤ j using the old First j p and transported release
function with w.P = d.point. This gives QuarterGate on the old row.
No usability is required of the target.

ReaderInstalledDecode2752 verifies both deep operands and the genuine
seed query at the high half of the column key.

ReaderInstalledRead2752 transfers the seed and genuine nonseed words
to a destination agreeing on the nonfree portion of D.

ReaderInstalledZeros2752 constructs compute on the deep subtable and
recovers both actual operands for the packet family at a place.

ReaderInstalledMessage2752 transports the grant predicate to the
destination by identifying every issued digest answer.

ReaderInstalledQuarter2752 supplies the old QuarterGate on a usable
draw including the suffix, event, layout, both zeros and hidden field.

## RunGrid and the two writer consumers

For B : Draw Ω Empty V N D, baseOf : Ω × Half × Half → C,
table and trial on the same product and secret : C → SecretKey, set

    Traced B trial := ∀ y (u : B.usable y.1), ∃ d S h,
      Attached d S h (key y.2.1 y.2.2) (B.gate ⟨y.1,u⟩ y.2.1 y.2.2) ∧
      (trial y).P = d.point.

This follows from attachedExpanded and the digest-point identification
for the member at the inverse link. Assume deep and message coverage,
the RunGrid hash and grid clauses, secret (baseOf y) = (trial y).sk,
and every time is an event on unusable rows. Then construct

    ∀ z p (a : VisitWitness (trial z) D C p),
      AtSource baseOf table (compute secret) trial z a → QuarterGate a V.

Take an old y and j supplied by AtSource. If y is unusable then
a.clear excludes the mandatory event at a.stop < a.old.N. Thus
apply grid and Traced on y, rewrite the trial to a.old and apply
quarterGate using the hash equality on y, its secret obtained from
OnDraw.seed and the given old pair equality. Classical choice out of
Nonempty supplies the record without eliminating a proposition into
data. No identification of the source with the target is used.

For R9a let PanelAt w b es m rel be the existential in trialWriterB.
Given this predicate at every signing node in InputsB, introduce the
node, select its witnesses and apply preparedB. Thus the consumer

    theorem splitInstalled (w : Trial K) (b : PanelData w)
        (input : ∀ i < w.N, w.Clear → w.Agree i →
          ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
            PanelAt w b es m rel) :
        SignSplitKG programs w.sk w.h w.p w.tree w.x (fun _ => 1) w.Keep w.E
          (ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits) False w.N

uses splitB with physicalBootGoal. Separately trialInputsB has the
signature of trialInputs with Prepared replaced by PanelAt. Apply
trialInputsFromWriter with trialWriterB on the prior node. In
particular its panel argument does not require Clear.

ReaderInstalledTrace2752 projects the full installed source to
RunGrid.gate through tracedExpanded and runGate.

ReaderInstalledSplit2752 uses a single PanelAt predicate for
splitInstalled and trialInputsB with their respective time ranges.

## One retained output suffices for every reached offer

The banked field service appears to need an independent physical visit
for every paid record and path. It suffices to give one visit at the
actual successful retained output. For fixed w and m let

    issuedKey w m z :=
      let r := Signer.IssueWire.wire.salt z
      (r, (w.h (Issued.SplitSalt.ask m r)).toFin)

and define OutputRows w rows m by

    ∀ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
      w.kept (w.place m z) →
      ∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
        readOutput sub.sizes sub.layout .sign T = z →
          Visit rows (issuedKey w m z) T.

This is the retained physical visit of R9aFields2752. Its hypotheses
only concern a successful kept call and its actual terminal state.
The panel table is fixed before the call. Its payload does not read
the run witness. Use the following implication with the installed
scan plan d.plan.

    theorem fieldsOfOutput (w : Trial K) (b : PanelData w)
        (es : History size) (m : Message) (rel : K × Coord → Bool)
        (rows : TicketRow.Table) (base : Panel size K)
        (panel : b.panel = TicketRow.panel rows base)
        {pair tree} (d : w.InstalledAt b m pair tree)
        (visits : OutputRows w rows m) {z : Signature size}
        (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z)
        (kept : w.kept (w.place m z)) :
        w.FieldsAtReturn b es m rel d.plan

Apply from_result physicalBootGoal to get the actual halted state T
with returned bytes z and take its one visit. For an arbitrary x in
FieldsAtReturn use x.scan.live to get x.i < 2^25. The hypothesis
Arrived at the offer and from_offer on this same T identify the
salt of z with b.d.line (b.r m) x.i. Consequently the second
component of the key is d.plan.scan.answer x.i by PanelData.frame
and the definition of planOfRetained. The payload on this argument
is returned T by Visit.result. Apply fields_iff on the same T to
handle every attached path. No comparison of two paid runs or
induction over failed offers is needed here.

At each active sign take the successful kept z supplied by activity.
Thus PanelAt follows from the installed scan and OutputRows at that
message. For the clear-trial split use signSplitKG_launch with
w.fits and a last-writer proof obtained by sign_step and replyB
on this single active node. Requiring visits at inactive or failing
signs would be unnecessary. For the prior-sign consumer use
trialWriterB directly with the same panel proof.

ReaderInstalledOutput2752 derives the full returned-offer field
predicate from the retained visit on the actual successfully issued key.

ReaderInstalledActive2752 supplies panelOfActive, priorOfRows and
splitOfRows, with visits demanded only at successful active signs.

## Resolve the signing payload, salt starts and scan cells

Replace the free signing payload by one computed from a fixed game g,
a top mark μ, retained places A, ticket rows r, a full salt word per
message s, and ordinary background h. For each salt-message pair
(u,m) let y = h (msg u m) and define

    digest μ A h (u,m) :=
      (pick μ y).bind fun p => if held A p then some y.toFin else none

and starts s m := SaltWire.start (s m). The signing function ignores
the history and returns the packed row at the opening of m in
config g, starts s and this digest table, or none on an absent
opening or absent row. Use this as the payload field of the Menu.
The argument of the ticket lookup retains the salt and answer, so
one panel serves all signatures.

First establish the exact wire identities for the actual sign entry.

    theorem saltWire (sk : SecretKey) (m : Message) :
        let q := SaltWire.seed (tailEntry sk m)
        Salt q ∧ Gen sk q ∧ saltPayload q = m

Use StartupGuard.initial_inputs to identify the low two key words
and all four message words. block_toNat gives the sum
2 + 2^64 (sk mod 2^128) + 2^192 m. The two short words and tag fit
below bit 192. This gives the salt form, Gen by candA and the message
by division and reduction modulo 2^256. Apply installed_salt followed
by fullGate_genuine. If these sign-entry packets lie in D, Keeps
transfers the same equality to the trial hash, proving

    ∀ m, starts s m = baseOf (tailEntry w.sk m) w.h.

For an OnDraw trial whose common layer has this signing function,
its service sign projection at any view is definitionally the
payload of TicketRow.panel rows base applied to the opening.
This and the starts equality build PanelData w, with room 2^25
by the length 2^26 of config and line by congruence under addition.

For the resulting panel b, set μ = mark pair, A = w.kept. Then

    ∀ i < 2^25, b.H (b.d.line (b.r m) i,m) =
      (pick (mark pair) (answer (tailEntry w.sk m) w.h i)).bind fun p =>
        if held w.kept p then some (answer (tailEntry w.sk m) w.h i).toFin else none.

Indeed the ordinary answer at that message packet equals the
destination answer by message_eq. PanelData.frame turns the latter
into the actual indexed lookup. Substitute it in both positions
of digest. Thus InstalledAt requires only height, token, top, boot
and a successful visit witness for each kept place, with no line,
cell, word or panel sign equalities left to the caller.

ReaderInstalledSalt2752 identifies the low-half salt query and
recovers its decoded message and installed start on the full gate.

ReaderInstalledPanel2752 builds the ticket-only signing menu, panel,
all scan-cell equalities and the resulting InstalledAt instance.

## Expanded signing row and boot

An actual signed row consists of a Signing, a Menu before replacing
the payload, a seed array and a tree. Set its point to point2752.
Use Signing.menu on the extension of the ordinary words at the
member and use the salt array from that very Signing. On the
expanded source, at the inverse-link member t.1, attachedExpanded
is the row field of Signing.Match. The salt field is saltFull
applied to the same ordinary record, raw table and swapped
auxiliary cells in the definition of Template.expanded. Hence

    OnDraw w B ω i j → (∀ m, saltQuery (key i j) m ∈ D) →
      (∀ u m, msg u m ∈ D) → w.kept = row.menu.active →
      row.signing.Match row.menu h w B ω i j row.seed

where h is the ordinary extension there. Taking w.P = point2752
also discharges the point identification of Traced.

Given x : r.Match d h w B ω i j S and w.P = point2752 define

    Evidence r w m :=
      (∀ p, w.kept p → ∃ t, Witness w.sk m (mark r.pair) w.h p t) ∧
      OutputRows w r.rows m.

If evalWithAnswerFn w.h (root scanFull w.sk) = some r.pair,
topAgreement applied at any m gives a TopAgreement whose returned
lemma supplies the boot tree. There is no need to assume a boot
trace in addition to this top equality. The height and token are
197 and 75723 by the point identity. Use Match.install and the first
component of Evidence, then pair this with its second component to
obtain ActiveRows at the node. Thus with an Evidence supplier at the
actual node we obtain

    w.Agree i → w.Active i → IsSign w.p w.tree w.x i → w.Agree (i+1)

by priorOfRows, and the same suppliers at the active clear nodes
give SignSplitKG by splitOfRows. Both applications use reflexivity
for the ticket panel.

ReaderInstalledEvidence2752 supplies Match.prior and Match.split,
obtaining the boot from topAgreement without an extra tree witness.

ReaderInstalledExpanded2752 supplies SignedRow.trace for runGate
and SignedRow.signingMatch for the two banked consumers at the
same member of the expanded source.

## Actual trials on the expanded draw

Fix adversary a and cap Q. For any coins c and public key k define

    treeAt a Q c k := ReaderService.pad starQuery 3115008
      (compile programs (underCap a (Q-2)) c k).

Take trialSites a Q to be the union of the honest footprints over
all secret keys and messages and the rawScope sets of treeAt over
all secret keys, public keys and indices in (coinSample a).I. This
is finite even though Coins is a function space. Call the first
union honestQueries. Include trialSites in extra before forming
scope a extra. Then

    theorem honest_mem (sk : SecretKey) (m : Message) (h : Hash)
        (q : Query) (hit : q ∈ queryList h (sub.honest sk m)) :
        q ∈ trialSites a Q
    theorem tree_mem (sk : SecretKey) (c : (coinSample a).I) (k : PublicKey) :
        rawScope sk (treeAt a Q ((coinSample a).out c) k) ⊆ trialSites a Q

by calls_subset_footprint (calls and queryList use the same fold)
and injection into the unions.

For B : Draw Ω Empty V (Q-6) D with trialSites a Q ⊆ D take the
trial at z = (o,i,j) with sk = key i j, h = extend D ∅ (B.lastTable o i j),
D, c = B.coins o, adv = a, cap Q and P = point2752. On a usable o
take the actual gridServiceP, B.labels and gridIEP and set kept to
the active predicate at the inverse-link member. Off the usable
set take the constant zero service, the unique labels, True for E
and False for kept. Give the public key by a function on all copies.
The application uses the common prepared key on usable rows and
allows a separate fallback on other copies. For this trial construction

    theorem onDraw (u : B.usable z.1)
        (same : treeAt a Q (B.coins z.1) (pk z) = B.tree ⟨z.1,u⟩)
        (coin : ∃ c, B.coins z.1 = (coinSample a).out c) :
        OnDraw (trial z) B ⟨z.1,u⟩ z.2.1 z.2.2

by reducing the usable branches and tree_mem. The height and token
fields and equality of P on any two copies are reflexive. The hash
identification with a physical destination follows by rewriting a
table equality. Two trials with equal secrets, coins and public keys
have equal secrets, trees and lengths by congruence.

To realize same, build SignedRow.tree at member u with the actual
coinAt T a D R u.val and public key packetKey h pair, where h is
the ordinary extension at u and pair is the signing row's top pair.
The inverse link extracts the member without modifying the coin
index. Thus the coins equality reduces to reflexivity and the
outer usable key is that same packetKey. Use the active predicate
of that member. This supplies OnDraw and kept for signingMatch.

Caution about the older RunGrid.common premise. The base of the
physical PM law retaining just raw, secret and player coins need
not determine the public key. For example fix the two top nodes
and change the root merge answer on an otherwise identical table.
A player branching on the changed public key bit can issue different
first queries. This address is outside the quarter tuple. Thus the
erased-table equality supplied at an actual paired visit is relevant
to a common-tree proof. The unconditional claim for base alone
does not follow from the nonce projection law.

ReaderInstalledSites2752 and ReaderInstalledTrial2752 supply the
finite trial requests, total trial family, OnDraw, point and kept
identities, unusable event and tree congruence.

## 12. Generated key and tree on the installed copies

Write `actualKey sk H := (evalWithAnswerFn H (programs .keygen sk)).getD 0`,
`last B z := B.lastTable z.1 z.2.1 z.2.2`, and use
`drawKey B z := actualKey (key z.2.1 z.2.2) (extend D ∅ (last B z))`
as §11's pk on every row. The exact common implication is

```lean
∀ p y z, keptProjection base (last B) hb compute p y =
  keptProjection base (last B) hb compute p z →
  (t y).sk = (t z).sk ∧ (t y).tree = (t z).tree ∧ (t y).N = (t z).N
```

where `t := trial a Q B inside (drawKey B) kept`, assuming equal base
implies equal key halves' combined secret and equal coins. Project equality
to the first coordinate. On the remaining coordinates the same equation
constructs a Fibre, hence Fibre.keygen at the common secret identifies the
two optional outputs. Apply getD and trialCommon. No top success is needed
here. The base alone cannot determine a tree that branches on the public key.

For a signed row with ordinary oracle h and top pair p put
x = KeygenTie.narrow p, q₀ = merge x, q₁ = repeatQ 0 (h q₀),
q₂ = repeatQ 1 (h q₁), L = {q₀,q₁,q₂}. Require L ⊆ D. Add L to keep
and fixed in the input menu. Use treeAt a Q (coinAt T a D R u.val)
(packetKey h p) as the tree, retaining the row's seed and signing fields.
On the expanded draw B, use the inverse link member u at ω and set
kept ω to that member's menu.active. The two target statements are

```lean
evalWithAnswerFn H (Top.root Top.scanFull sk) = some p →
  (∀ q ∈ L, H q = h q) → actualKey sk H = packetKey h p
∀ (z : Ω × Half × Half) (u : B.usable z.1),
  OnDraw (t z) B ⟨z.1,u⟩ z.2.1 z.2.2
```

The latter assumes the displayed top success at the member's p on the
actual last oracle H with sk = key i j, for each usable column. To avoid
circularity, derive Keeps directly from dest_same on the last table,
before identifying trees. Each of L has a tree classification and no chain
classification, hence belongs to upper and has a fixed prescription.
Decode family 3 there. Disjointness excludes a deep decode and the
prescription excludes a free gate, so Keeps followed by Place gives H q =
h q. The local keygen theorem and the successful scan reduce actualKey
to the root program. Rewrite its three reads in execution order. This
proves the first implication. In the second, coins are definitionally the
inverse member's sample. Substitute the key identity in treeAt and apply
§11 onDraw. This argument still needs the physical top hypothesis and
the column histogram for these particular amended menus.

Transcription in ReaderInstalledKey2752, ReaderInstalledRoot2752 and
ReaderInstalledCompiled2752 uses Bank.book ⊆ D for the three root sites,
by the upper header lemma. SignedRow.runMatch also supplies the exact
active set and the actual signed menu. Queue verification pending.

## 13. Fields of RunGrid for the generated trial

Use B = installedDraw rows Q sites back, t = runTrial rows Q sites back
inside, with b the base map, s its secret map, f the destination table map.
The result has type

```lean
RunGrid B b f hb (compute s) t
```

Assume `∀ y, f y = lastTableAt B y`, `∀ y, s (b y) = key y.2.1 y.2.2`,
`∀ y z, b y = b z → B.coins y.1 = B.coins z.1`, bank and message coverage,
and scanAt on each usable column. The remaining local input at any usable
z, arbitrary grid-mark witnesses h with AtSource, and fixed locator is
LocalFacts.retain, obs, source and target together with

```lean
∀ q u, u < (h q).stop → (t z).Agree u → (t z).Active u →
  IsSign (t z).p (t z).tree (t z).x u → signing.AtNode (t z) u
```

where signing is the inverse member's signer. This is evidence of visits
only for actual prior sign steps. In particular it has no Clear premise.

Substitute f by function extensionality. The hash is definitional.
Base equality gives the key equation by passing through s. Use §12 common
and grid, and installedPay at the definitionally fixed height and token
budget. Use runGate with the expanded trace and trialOff. All deep and
salt queries have first coordinate zero and therefore lie in the bank.
For LocalFacts.point, AtSource identifies the old trial as some t y, so
both points reduce to point2752. Apply runMatch at z and Match.prior to
the supplied evidence to get LocalFacts.write. Pass the four observation
fields through unchanged.

### 13.1. Specialization to Recorded

Use the recorded-observation lemma assembleGrid. Replace the four
observation fields by `Recorded B b t recipe` and take the visit input at
every usable z in the following form.

```lean
∀ i < (t z).N, (t z).Agree i → (t z).Active i →
  IsSign (t z).p (t z).tree (t z).x i → signing.AtNode (t z) i
```

Since AtSource bounds stop by N, this implies the previous input. The same
Match.prior gives the write field at all such i. The trace, off, hash,
key, common, point, grid, deep and message arguments above give precisely
the other arguments to assembleGrid. For checking Recorded, the expanded
gate has M, hid and U definitionally equal to the compiled menu's M h,
hidden and upper h. Indeed fullGate updates only T and its placement
proof, and adding the signing function changes only the menu payload.

ReaderInstalledRunGrid2752 transcribes §13.1 as gateFields, advance and
runGrid. The queue check is pending. PriorEvidence refers to usable active
sign steps, including steps on a trajectory that may fail later.

## 14. Recover the paid callback without assuming a prepared reply

It suffices at each retained place to have upper success and one winning
physical order at a picked word. Specifically, let OrderAt w m p pair mean

```lean
Passed (S w.sk m 0 0) w.h p ∧
∃ sa a, pick (mark pair) a = some p ∧ WinningOrder w.sk m w.h p sa a
```

For PickedOrders take salt zero and the word from picked_at. In general
WinningOrder.successful at this word and salt supplies Witness. This
uses a single order at a place, with no assertion that the entire menu
wins for every salt. Match.install now gives InstalledAt for the active
message via topAgreement, independently of the callback payload.

For `d : w.InstalledAt b m pair tree` and a reached successful T, use a
second instance of the banked payment induction. Choose its output
predicate at i,p to be

```lean
∃ (x : Paid) (s t : MachineState),
  x.sk = w.sk ∧ x.m = m ∧ x.h = w.h ∧ x.i = i ∧ x.p = p ∧
  x.a = d.plan.word i ∧ x.r = b.d.line (b.r m) i ∧
  ReturnedOffer x s t ∧ Arrived (tailEntry w.sk m) w.h t
```

The boot arrival supplies both the initial bank and startup. At a paid
step form x from the scan and the payment. Apply paidSplit with that
bank. A zero supplies the failure required by PaymentsB, by selectPhys_some
and the failed visit. A success supplies x, the callback, and its arrival
by composing the scan advance with ReturnedOffer.arrived. The salt
equation is panelSalt at the active index. Apply from_banked at T.
No offered-fields lemma enters this induction.

For the actual retained signature z the result is

```lean
∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
  readOutput sub.sizes sub.layout .sign T = z →
  ∃ (x : Paid) (s t : MachineState),
    x.sk = w.sk ∧ x.m = m ∧ x.h = w.h ∧ w.kept x.p ∧
    issuedKey w m z = (x.r,x.a.toFin) ∧
    ReturnedOffer x s t ∧ Arrived x.entry x.h t ∧
    Arrived x.entry x.h T ∧ Issued.Halt im T
```

Use from_offer at the arrival to read the salt from z. Rewrite the ask
using b.frame at the same index. This gives the displayed ticket identity,
and read_pick at the selected word gives the place, hence retention.
Rewrite the two arrivals by the secret, message and hash equations.
The returned-offer certificate is now the only search trace needed to
relate a retained output to the installed numeric row. The table remains
fixed before this proof, independently of which callbacks were reached.

ReaderInstalledOrders2752 and ReaderInstalledPaid2752 transcribe §14
through paidHit. The latter uses the actual paid scan with its bank and
leaves only the physical retained-row comparison at that callback. Queue
verification is pending.

## 15. From retained records and orders to PriorEvidence

Keep the table fixed as in R9aFields2752. The receipt at a selected
callback supplies the following proof-only data.

```lean
def TraceHead (x : Paid) (s i : MachineState) : Prop :=
  ∃ (d w u z a b t : MachineState) (y : ℕ) (r : Retained x d w z s i),
    KeptHead r ∧ Front x d w y u z a b ∧ Launch x d w ∧ Held a b s t
```

The transport goal is `∀ x s i, ReturnedOffer x s i → TraceHead x s i`.
At the hit of Front.offerPairReceipt the induction has Held, Roots, the
left OfferReads, Done, and the success register. Thread nextReady from
RingCut.facts through the search, unchanged on every resume. With this
one extra argument Front.keptHead constructs r and its head. Package them
with the same Front and Launch in the successful selection predicate.
All the prefix and budget lemmas transport that predicate intact. No
choice of ticket or subsequent execution enters the induction.

For fixed w, m and rows require the following comparison at a retained
physical callback, with q = (x.r,x.a.toFin).

```lean
∀ (x : Paid), x.sk = w.sk → x.m = m → x.h = w.h → w.kept x.p →
  ∀ d v u z a b s t i y (r : Retained x d v z s i),
    ReturnedOffer x s i → Arrived x.entry x.h i →
    KeptHead r → Front x d v y u z a b → Launch x d v → Held a b s t →
    ∃ row, rows q = some row ∧
      row.Sources q (profileIndex r.a) r.reads r.o ∧ SavedLink row x.h s
```

These are exactly the projection and common-trace obligations on the
numeric ticket table. They make no assertion about terminal memory or
returned bytes. Apply paidHit to each terminal T. Decompose its offer by
the transport goal, apply the comparison and rewrite the ticket. Together
with Paid.rootWords and the arrivals this is Visit by construction, giving
OutputRows. For a matched signer at the actual top pair, use OrderAt to
get the live witnesses. Obtain the boot tree via topAgreement and apply
Match.install and the previous OutputRows argument. This proves Evidence.
In particular

```lean
(∀ x s i, ReturnedOffer x s i → TraceHead x s i) →
  PhysicalPrior rows Q sites back inside →
  PriorEvidence rows Q sites back inside
```

under the domain, scan and message hypotheses of §13. PhysicalPrior has
the same active prefix quantification, requiring just OrderAt on kept
places and the above comparison at the actual sign message. Use runMatch
on that usable column and apply the Evidence result. Neither the row
nor its support is selected by looking at successful executions.

ReaderInstalledHit2752 and ReaderInstalledPrior2752 supply priorEvidence
from PhysicalPrior and the trace transport. They do not assume a matched
terminal output as part of NumericRows. Queue verification is pending.

## 16. Route the ticket table before the draw

The numeric table in §15 can be built from a partial record lookup indexed
by the place and the ticket. Let Values carry only saved slots, the two
ring sibling values, a bank of 21 marks, four nonces, the ring nonce, four
leaf quotients and the sibling vector. For a given pair of roots and a
fixed activity predicate define

```lean
def table (pair : Node × Node) (active : Place → Prop)
    (get : Place → TicketRow.Key → Option Values) (q : TicketRow.Key) : Option TicketRow :=
  (pick (mark pair) (BitVec.ofFin q.2)).bind fun p =>
    if active p then (get p q).map (fun v => v.row pair p) else none
```

Here v.row fills in profile p and Top.quotient of the opposite root
(right when the fourth place index is below 256, left otherwise). This
tests routing on every ticket and is fixed independently of all reached
offers. No salt is stored. For a paid success x use q = (x.r,x.a.toFin).
The selected place is x.p by selectPhys_some. Determinism of the scan
with the same sk and h gives x.roots = pair from x.top. Consequently

```lean
active x.p → get x.p q = some v →
  table x.roots active get q = some (v.row x.roots x.p)
```

To prove NumericRows for this table it suffices at the callback r to
supply the lookup equation, SavedLink on the projected row, and the
remaining coordinate identities of Values. For the sibling entries use
the values at r.pr.earlier.siblingAt rather than any comparison with a
returned path. The source_at lemma and r.source give exactly the required
opposite values. The profile equality is r.idx reversed. The salt field
follows from Paid.salt_eq, and the root equality is definitional by
Paid.across. This gives TicketRow.Sources and hence the NumericRows
conclusion. The physical lookup and saved-slot comparison still have to
come from the exposed menu.

ReaderInstalledRoute2752 builds the table and ReaderInstalledLookup2752
proves Routed.numeric for it. The lookup may depend on the frozen menu
and ticket. Projected still requires a saved-slot comparison and the
listed non-routing values. Queue verification is pending.

ReaderInstalledRecover2752 completes the trace transport in §15 by
ReturnedOffer.keptHead on the banked payment receipt. SignedRow.ofPhysical
therefore needs no separate TraceHead input. The physical order and
numeric comparison obligations remain. Queue verification is pending.

## 17. One lookup per row before expansion

Use one fixed function get u of place and ticket for each member u.
Define routeRows rows get u by updating only (rows u).signing.rows
with table at that signer's pair, (rows u).menu.active, and get u.
Let rs be this modified family. All draws, trials, scan hypotheses and
menu observations below use rs. This avoids transporting a run through
a change to the signing function.

For a usable column z and inverse member u let w be its trial. At every
active agreeing sign step on m before w.N require

```lean
(∀ p, w.kept p → OrderAt w m (rs u).signing.pair p) ∧
Routed.Projected w m (get u)
```

Call this condition LookupPrior. Then the two conclusions are

```lean
LookupPrior rows get Q sites back inside → PriorEvidence rs Q sites back inside
RunGrid (installedDraw rs Q sites back) base dest hb (compute secret)
  (runTrial rs Q sites back inside)
```

The first uses the coverage and scan hypotheses in §13.1. At z trialKept
identifies the actual retention function with the one used for the table.
Use scanAt to specialize Routed.numeric and rewrite that function in the
table. This proves PhysicalPrior with the given orders. Apply ofPhysical,
using the retained head stored by the payment search. For the second
conclusion also assume the destination, key and coins equations of §13
and MenuRows for rs at the chosen rebuild function. Apply recorded to
MenuRows and combine with the first conclusion by runGrid. The two
uses of the inverse member therefore agree even when the queried ticket
and the trial depend on earlier signature replies.

ReaderInstalledLookupGrid2752 transcribes routeRows, ofLookup and
lookupGrid. Queue verification is pending. The proof still needs the
per-member lookup with its projected value agreement, as well as the
physical order, menu, scan, coverage and destination hypotheses.

## 18. Saved slots from the model seek entry and three upper callbacks

A limitation of LowRun is that its start is existential in SavedLink.
For any Offer s i one could use i as start and the empty trace of length
zero with FixedHead s s. The relation therefore does not certify that a
reference menu was frozen before the draw. Keep the separate quantifier
order of §17. We can discharge SavedLink using actual callback states
when there is an independent proof of the pre-callback values.

For an actual returned offer x s i recover its ring entry z and prefix
lengths n,m via the payment receipt. The following trace exists.

```lean
∀ {n s}, Prefix image h cut s t n → ∃ qs, TracePrefix h cut s t n qs
```

At zero use Prefix.zero. At a successor use Prefix.split, cancel the
initial valid hash or ordinary step, and prepend the corresponding
single-step trace to the induction result. Apply to both segments z to s
and s to i and concatenate. This supplies LowRun on the actual prefix
starting at z with the real offer and FixedHead s s. There is no need for
a common startup across different messages in this use.

The inner selection also carries a launch, a Front and nextReady. Obtain
the prior with upper stages from Front.headPrior and move it from the
ring entry to the callback input by the two spans of Front.callbackTrail.
For each layer the stage's SelectedUpper supplies Completed and Back.
The same callback on both sides satisfies selectedWords by reflexivity.
Consequently, for a row with the paid profile,

```lean
ReturnedOffer x s i → row.profile = profile x.p →
  (SavedLink row x.h s ↔ ∀ j hj, row.saved j hj = (triple s.mem j).toNat)
```

Use SavedLink.read forwards. Backwards use the above actual upper prior
and full physical trace twice, with identical hash. All the numerical
content in this direction is proved before introducing SavedLink.

For an actual Held a b s t and KeptHead r the latter obligation reduces to

```lean
∀ j hj, row.saved j hj = (savedValue (x := x) r.pr b j).toNat
```

Indeed below 48 the model seek entry b agrees with s by Front.lowSaved.
The remaining saved intervals start at 69, 91 and 112 and end before 91,
112 and 134 respectively. Subtract the interval start and apply
KeptHead.fixedMark at that layer. These are exactly the three upper
sources in savedValue. Thus Projected follows from lookup, Aligned and
this pre-callback comparison. No lookup is defined by searching physical
completions.

ReaderInstalledSaved2752 and ReaderInstalledEntry2752 transcribe the
full trace construction, savedIff and projectedOfEntry. Availability is
a separate lookup hypothesis. Queue verification is pending.

## 19. Forward induction for the saved ring cut

The previous Series.read conclusion is not enough to identify the
original saved value. With one link and a constant zero oracle the two
distinct inputs 0 and 1 have the same completed node. Equality after
completion does not imply equality of the inputs. Preserve the stronger
fact at the actual write, before evaluating any of the remaining links.

Write cutNode h hd base k n rad x for the node at degree k of a column
started at degree n, with first radix rad. At n = 0 return x. At n+1
return x when k = n+1, otherwise recurse at n, with radix 131 and input
Unary.decode (h (Unary.query hd (Unary.tag base n) x)) rad.
Only k ≤ n is used. The additional Series field is

```lean
cut : ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (b+256*k)) →
  atWord t (cell m) = cutNode h (s.getMem 4096) (w b) k n (s.getReg .x3) (regs s)
```

At zero the marked turn writes exactly regs s. For the successor with
turn s to t, link t to u, and tail u to v, split on k = n+1. At the
highest degree no later link targets this slot. Otherwise target.move
and target.tag_unique identify a tag b+256*k' at k' ≤ n with the tag at
n+1. Taking natural values is injective here by the existing fit bound.
Apply tail.keep, offCell at the link and Turn.read at the initial turn.
At k ≤ n, transfer the target to u by target.move. Apply the inductive
cut equality, rewrite u's radix by LinkRead.reset and registers by
LinkRead.step. The header is unchanged, and turn.serial and tagDown
yield exactly Unary.tag (w b) n. The turn preserves both registers and
radix used by the hash. These equations give the recursive clause.
The existing stamp, completion and non-write conclusions are unchanged.
This leaves the initial node, particularly the seed at degree 35, as a
separate launch obligation.

Transcription in ReaderInstalledForward2752 puts the extra field on
ForwardSeries extending Series. Its zero and successor proofs project to
the unchanged column proofs. Queue verification pending.

## 20. Actual seed read

The seed block at 94 loads the two secret words at 16 and 24 and sets
the third register to zero. It adds 8960 to x4 and writes this tag at
4104. The packet words at indices 3 and 4 are zero, and 5 through 7
are exactly Unary.words applied to the loaded triple. Index 2 is the
existing pad. Use hashInput_eq_mkQuery with the preserved input pointer
and length and discharge each of its eight word equalities. After the
call, writeHash_getMem_words at the output pointer 4160 supplies the
two loads. The third register is cleared and x3 is set to 135.

```lean
def seedNode (x : BitVec 256) : Node :=
  ⟨x.extractLsb' 0 64,x.extractLsb' 64 64,0⟩

def SeedRead (h : Hash) (s t : MachineState) : Prop :=
  t.getReg .x3 = 135 ∧ (s.getMem 4112 = 0 → regs t =
    seedNode (h (Unary.query (s.getMem 4096) (s.getReg .x4 + w (256*35))
      ⟨s.getMem 16,s.getMem 24,0⟩)))

theorem seedRead (h : Hash) (p : Port s) :
    SeedRead h s (readSeed.res.toState (answer h (seed.res.toState s)))
```

Apply at the same explicit endpoint as Stamped.seedRun and seed_exact.
In particular this statement uses the incoming base at pc 94. The
column setup supplies that base before the call. No high digit of the
seed reply is used.

ReaderInstalledSeed2752 transcribes the packet and reply lemmas and
combines them in seedRead. Queue verification pending.

## 21. Forward descent at the stamped endpoints

Work in Twin. Use ForwardColumnStart extending ColumnStart with

```lean
  actual : s.getReg .x31 ≠ 0 → SeedRead h (enter.res.toState s) t ∧
    (enter.res.toState s).getReg .x4 = w (initial i j)
```

Define ForwardColumnWay, ForwardLine, ForwardRowWay, ForwardDescentLog
by the respective definitions in SignLogRingReadRaw2752 with ColumnStart
and Series replaced by their forward extensions, recursively using the
forward objects in each constructor. The exact public conclusion is

```lean
theorem descendForward (h : Hash) (k : ℕ) (hk : k ≤ 44)
    (l : Start d (k+1) s) (r : Start d (k+1) t)
    (x : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (y : t.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (eq : Common s t) (ready : ReadyPair d (k+1) s t) :
    ∃ u v, Descended h d k s t u v ∧
      Stamped h s u (blocks s d k) (allowance k (blocks s d k)) ∧
      Stamped h t v (blocks s d k) (allowance k (blocks s d k)) ∧
      (RowInput d (k+1) s → RangeResult s u k) ∧ ForwardDescentLog h d k s u
```

Repeat the simultaneous construction of SignLogRingReadTrace2752 in
a separate module because the old existential discards the new data.
In the seed call, retain seedRead on the left in addition to the paired
value agreement. At launch, enter computes the base by shifting the
column index and adding the lane. Record that equality together with
the read. In the pair case the guard is zero and actual follows by
contradiction. At chain length zero apply ForwardSeries.zero to the
turn. At positive length pass the decremented serial and preserved
path and pad to the recursive call. Apply ForwardSeries.succ to the
turn, link and recursive witness. Column saving retains this very
launch and chain. The prefix induction adjoins that column at index i
and ends at width d j. Setup and swap frame the resulting line and
the descending induction prepends this row to the recursive log.
The costs are identical since each strengthening records a property
of an existing transition without adding a transition. In particular
no equality of endpoints from unrelated existential runs is assumed.

ReaderInstalledForwardLog2752 and ReaderInstalledForwardTrace2752
transcribe the strengthened witness and descent. The original paired
trace module remains unchanged. Queue verification pending.

## 22. A prefix invariant for both stored coordinates

```lean
def firstNode (h : Hash) (s : MachineState) (j i n : ℕ) : Node :=
  if s.getReg .x31 = 0 then
    Unary.decode (h (pairQuery (s.getMem 4096) (w (initial i j+256*n))
      (labelPair s j i).1 (labelPair s j i).2)) 131
  else seedNode (h (Unary.query (s.getMem 4096) (w (initial i j) + w (256*35))
    ⟨s.getMem 16,s.getMem 24,0⟩))

structure ForwardData (h : Hash) (s t : MachineState) (j i n : ℕ) : Prop where
  finalNode : labelAt t j i = closeAt h (s.getMem 4096) (w (initial i j))
    (capRad s n n) n (firstNode h s j i n)
  marked : ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (initial i j+256*k)) →
    atWord t (cell m) = cutNode h (s.getMem 4096) (w (initial i j)) k n
      (capRad s n n) (firstNode h s j i n)

theorem ForwardLine.cells (line : ForwardLine h d j n s i t)
    (hi : i ≤ 2049) (hj : j ≤ 45) (hn : n < 64)
    (pad : s.getMem 4112 = 0) (cond : ColumnInput d j s) :
    PrefixCells h d j n i s t ∧ ∀ c, c < i → ForwardData h s t j c n
```

On one column erase the extra fields to obtain ColumnWay. Identify the
launch registers by ColumnStart.parent when x31 is zero, and actual
when nonzero, using that enter preserves memory. The starting radix
is 131 and 135 respectively. Frame preserves the header. The final
buffer label therefore follows by saveRead and endValue. For a mark,
use savedCell and cut after moving the target through Hold.

Induct on the line, retaining PrefixCells via its existing step lemma.
At the newest column the old prefix preserves both child labels by src,
the secret words and header by frame, and x31 by guard. Hence both
firstNode and capRad are unchanged. At an older column, preserve the
buffer by ColumnWay.preserve. A second write to its marked slot would
force equal serials by target.tag_unique, contradicting serial_ne under
the stated bounds. The nonwrite part of ColumnWay.result now transports
marked. No output equality is inverted.

ReaderInstalledForwardLine2752 implements the prefix invariant by
projecting each forward column to the existing column theorem for
nonwrites. Queue verification pending.

## 23. Pointwise equations suffice for every cut

Use RowRead. A table V j i k is indexed by row, column and degree.
Define chainLen j to be 35 on row 45 and Forward.rowCap j elsewhere.
Define inputRad j k to be 135 exactly at (45,35) and 131 otherwise.
Let childrenAt V j i be the pair of degree-zero entries of row j+1 at
2*i and 2*i+1 reduced modulo 2049. Use the following interface.

```lean
abbrev Nodes := ℕ → ℕ → ℕ → Node

structure Equations (h : Hash) (A : Accepted) (lo hi : BitVec 64) (V : Nodes) : Prop where
  seed : ∀ i, i < width (Forward.depth A) 45 →
    V 45 i 35 = seedNode (h (Unary.query (Unpack.tag A)
      (w (initial i 45) + w (256*35)) ⟨lo,hi,0⟩))
  pair : ∀ j, 2 ≤ j → j < 45 → ∀ i, i < width (Forward.depth A) j →
    V j i (chainLen j) = Unary.decode (h (pairQuery (Unpack.tag A)
      (w (initial i j+256*chainLen j)) (childrenAt V j i).1 (childrenAt V j i).2)) 131
  link : ∀ j, 2 ≤ j → j ≤ 45 → ∀ i, i < width (Forward.depth A) j →
    ∀ k, k < chainLen j → V j i k = Unary.decode
      (h (Unary.query (Unpack.tag A) (Unary.tag (w (initial i j)) k)
        (V j i (k+1)))) (inputRad j (k+1))

theorem Equations.cut (eq : Equations h A lo hi V) (low : 2 ≤ j) (high : j ≤ 45)
    (inside : i < width (Forward.depth A) j) (hn : n ≤ chainLen j) (hk : k ≤ n) :
    cutNode h (Unpack.tag A) (w (initial i j)) k n (inputRad j n) (V j i n) = V j i k
```

Induct on n. Zero forces k = 0. At n+1 the highest cut is immediate.
For a strict cut, the first step is exactly link at n. Since n is
strictly below chainLen j, inputRad j n is 131 even on row 45. Apply
the induction hypothesis. At k = 0 the recursive cut agrees with
closeAt by induction using closePlain on the tail. This also identifies
the final buffer without any inverse operation on hash outputs.

For the next row, both reduced children of a column in range are in
range. Indeed 2*i+b is strictly below twice the old power of two
for b ≤ 1, reduction cannot increase it, and the remainder is < 2049.

ReaderInstalledEquations2752 transcribes the node interface, the cut
and endpoint reductions, and the child range lemma. Queue verification
pending.

## 24. Evaluate a row at its physical sites

```lean
def BufferAt (A : Accepted) (V : Nodes) (j : ℕ) (s : MachineState) : Prop :=
  ∀ i, i < width (Forward.depth A) j → labelAt s j i = V j i 0

structure Landing (A : Accepted) (V : Nodes) (j : ℕ) (t : MachineState) : Prop where
  buffer : BufferAt A V j t
  mate : atWord t (cell (j+1)) = V j (other A j) (Forward.value A j)
  guard : j = 45 → atWord t (cell 0) = V 45 (active A 45) (Forward.value A 46+13)

theorem Equations.layer (eq : Equations h A lo hi V) (low : 2 ≤ j) (high : j ≤ 45)
    (row : ForwardRowWay h (Forward.depth A) j s t)
    (input : RowInput (Forward.depth A) j s) (p : Params A s)
    (left : s.getMem 16 = lo) (right : s.getMem 24 = hi)
    (prev : j < 45 → BufferAt A V (j+1) s) :
    Landing A V j t ∧ LayerAt h A j s t ∧ RowInput (Forward.depth A) (j-1) t
```

Write u and v for the endpoints of the line inside the row. Setup
preserves memory and gives the guard tag at row 45, zero elsewhere.
Thus degree equals chainLen and capRad at the starting degree equals
inputRad. At row 45 firstNode uses the two preserved words and seed.
Below it, childInside and prev identify the ordered pair, so use pair.
Substitute these three identities and the preserved header in §22.
For every column the endpoint follows from cutZero and §23 at k = 0,
and the selected cell follows from §23 at its own degree. Swap preserves
memory, so both equalities transfer to t.

Use Forward.in_row for both selected columns. The sibling degree fits
by digit_le, using 13 ≤ 35 at the top. Its tag is Tags.want composed
with Params.mate. The guard digit is at most 22 so adding 13 fits 35,
and Tags.guard followed by Params.guard identifies the active tag.
Apply endLayer to the very same PrefixCells for the untouched slots.
Use the row bound and frame to pass RowInput to the next row.

ReaderInstalledLanding2752 transcribes launchNode and layer. The
equations relate the same table to every output column and mark.
Queue verification pending.

## 25. Preserve the evaluated marks to the end of descent

```lean
structure Reached (A : Accepted) (V : Nodes) (k : ℕ) (s : MachineState) : Prop where
  buffer : k < 44 → BufferAt A V (k+2) s
  marks : ∀ j, k+1 < j → j ≤ 45 →
    atWord s (cell (j+1)) = V j (other A j) (Forward.value A j)
  guard : k < 44 → atWord s (cell 0) = V 45 (active A 45) (Forward.value A 46+13)

theorem Equations.reached (eq : Equations h A lo hi V)
    (path : ForwardDescentLog h (Forward.depth A) 44 s t)
    (p : Params A s) (input : RowInput (Forward.depth A) 45 s)
    (left : s.getMem 16 = lo) (right : s.getMem 24 = hi) : Reached A V 0 t
```

Induct on the actual forward log with residual count k ≤ 44, starting
from Reached A V k s. At zero return this invariant. At count k+1 the
row is k+2, so either it is 45 with no buffer requirement or the old
buffer is precisely the one required by §24. Landing supplies the
buffer and mark of row k+2, LayerAt.upper preserves every higher mark.
At 45 install the guard by Landing.guard. Below 45 preserve it by
LayerAt.first. Pass the parameters and both secret words through Frame,
and the input by §24, then apply the induction hypothesis. At the
initial count 44 all three premises of Reached are empty. At count
zero the result determines cell 0, cells 3 through 46 and the row-two
buffer. This entails no statement about cells 1 or 2.

ReaderInstalledReached2752 transcribes the induction as advanceLog and
its full-length instance as reached. Queue verification pending.

## 26. Recovering a node from the installed label

For the wire projection use Unpack.node. For any 256-bit reply x:

```lean
theorem seedAmount (x : BitVec 256) :
    RootWords.amount (seedNode x) = x.toNat % 2^128

theorem replyAmount (x : BitVec 256) (r : BitVec 64) (nz : r ≠ 0) :
    RootWords.amount (Unary.decode x r) =
      x.toNat % 2^121 + (x.toNat / 2^128 % 2^64 % r.toNat)*2^121

theorem deepSeedNode (l : Loc) (x : BitVec 256)
    (seed : l.2.1.val = 45 ∧ l.2.2.2.val = 35) :
    Unpack.node (deepOperand l x.toFin).val = seedNode x

theorem deepReplyNode (l : Loc) (x : BitVec 256)
    (ordinary : ¬ (l.2.1.val = 45 ∧ l.2.2.2.val = 35)) :
    Unpack.node (deepOperand l x.toFin).val = Unary.decode x
      (if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then 135 else 131)
```

The first two loads concatenate to the residue modulo 2^128 by the
extraction formula. In the reduced case apply Combine.wide at width
121 with the third limb reduced by r. Its two shift counts are 57
and 7. Expanding limbs and value gives exactly the claimed amount
after replacing the extracted limbs by division and remainder.

For either projection, equality of the amount to the numeric label
forces the high limb below two since the label is below 2^129.
RootWords.to_words therefore converts this equality back into equality
of triples. For the seed use Bottom.firstWord. For the other two cases
expand SitePlan.outputLabel. The guard at (45,34) uses Bottom.guardWord
with modulus 135 and every remaining call uses Menu.label with 131.

ReaderInstalledNode2752 implements these equalities via Combine.wide
and RootWords.to_words. Queue verification pending.

## 27. Two operands in the physical eight-word packet

```lean
theorem pairAmount (hd lane : BitVec 64) (x y : Unary.Node)
    (left : RootWords.Fits x) (right : RootWords.Fits y) :
    (pairQuery hd lane x y).2.toNat = hd.toNat + lane.toNat * 2^64 +
      RootWords.amount y * 2^254 + RootWords.amount x * 2^383

theorem unaryAmount (hd lane : BitVec 64) (x : Unary.Node) (left : RootWords.Fits x) :
    (Unary.query hd lane x).2.toNat = hd.toNat + lane.toNat * 2^64 +
      RootWords.amount x * 2^383
```

Expand packWords_toNat at eight. For k equal to 62 or 63 and
a < 2^k, the word a OR (b shifted left by k) is
a + (b mod 2^(64-k)) * 2^k. This follows by reducing the shifted
integer modulo 2^64, then using the disjoint lower bits. Apply at 62
to the low two bits of the right operand's first and second limbs,
and to the high limb. The partial word at index 5 is below 2^63
because the right high limb is below two. Thus at 63 the insertion of
the low bit of the left operand is disjoint even here. Apply the same
rule at 63 to words 6 and 7. Each low residue and the corresponding
quotient in the next word recombine, and the fit bounds remove both
high-limb truncations. This yields the stated two offsets. In the
unary packet the right operand is zero, so equality of all words with
the pair packet at that operand gives the second formula.

ReaderInstalledPacket2752 implements the eight-word calculation and
the zero-right-operand specialization. Queue verification pending.

## 28. Exact equality with a deep query

```lean
theorem pairDeep (l : Loc) (x y : Lab) {hd lane : BitVec 64}
    (head : hd.toNat = 231 + l.1.val * 2^8)
    (tag : lane.toNat = Bottom.serial l.2.1 l.2.2.1 l.2.2.2) :
    pairQuery hd lane (Unpack.node x.val) (Unpack.node y.val) =
      deepQuery (l,x,y)

theorem unaryDeep (l : Loc) (x : Lab) {hd lane : BitVec 64}
    (head : hd.toNat = 231 + l.1.val * 2^8)
    (tag : lane.toNat = Bottom.serial l.2.1 l.2.2.1 l.2.2.2) :
    Unary.query hd lane (Unpack.node x.val) = deepQuery (l,x,0)
```

A Lab has value below 2^129. The three limbs loaded by Unpack.node
therefore have high limb below two and amount equal to the value by
ordinary quotient and remainder. Substitute these facts into §27,
together with the header and lane equations. The result is the value
of Bottom.packet. Its range bound and the zero block index give the
dependent query equality by query_eq.

For row j, column i, degree k in Bottom, the lane can equivalently be
w (initial i j + 256*k) or Unary.tag (w (initial i j)) k. Both have
value (k+1)*256 + i*2^14 + j*2^26, which fits in 64 bits by the row,
column and degree bounds. This includes the seed lane at k = 35.

ReaderInstalledQuery2752 implements both packet equalities and the two
serial formulas. Queue verification pending.

## 29. Local reads of the installed table

Only three proper shapes are needed. Define the following predicate
on the installed projection u and physical hash H.

```lean
structure Genuine (H : Hash) (sk : SecretKey) (u : Loc → Lab) : Prop where
  seed : ∀ l, form l = .seed →
    Unpack.node (u l).val = seedNode (H (deepQuery (seedCell sk l)))
  unary : ∀ l a, form l = .unary a →
    Unpack.node (u l).val = Unary.decode (H (deepQuery (l,u a,0)))
      (if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then 135 else 131)
  pair : ∀ l a b, form l = .pair a b →
    Unpack.node (u l).val = Unary.decode (H (deepQuery (l,u a,u b))) 131

theorem genuine (a : Attached d S h sk G) (keep : Keeps G D H)
    (cover : ∀ c, deepQuery c ∈ D) : Genuine H sk (U S h)
```

At a seed unfold U once. The seed branch of reply selects S l, which
is readSeed on the physical query, and §26 converts firstWord.
At each of the two remaining shapes, form excludes the seed indices
because the prototype enables every site. Thus §26 applies. The
installed reply equals h at the genuine packet, which readDeep
identifies with H on exactly this packet. Unfold operands and gen
using kind (proto u) l = form l. For unary the genuine pair is
(u a,0), and for binary it is (u a,u b). A binary location has row
below 45 by the pair branch of kind, hence its decoder radix is 131.
This calculation never requires a value for an out-of-range cell.

ReaderInstalledGenuine2752 transcribes the three local equations from
the installed reader. Queue verification pending.

## 30. Index the exposed labels by the machine counters

```lean
def asNodes (u : Loc → Lab) (p : Position) : Nodes := fun j i k =>
  if ok : (2 ≤ j ∧ j ≤ 45) ∧ i < 2049 ∧ k < 36 then
    Unpack.node (u (p,⟨j,ok.1⟩,⟨i,ok.2.1⟩,⟨k,ok.2.2⟩)).val
  else Unpack.node 0

theorem asNodes_read (u : Loc → Lab) (p : Position) (j : Bottom.Row)
    (i : Bottom.Site) (k : Bottom.Degree) :
    asNodes u p j.val i.val k.val = Unpack.node (u (p,j,i,k)).val

theorem chainCap (j : Bottom.Row) : chainLen j.val = (Bottom.cap j).val

theorem formPair (p : Position) (j : Bottom.Row) (i : Bottom.Site) (lt : j.val < 45) :
    form (p,j,i,Bottom.cap j) =
      .pair (p,⟨j.val+1,by have := j.property; omega⟩,Bottom.child i false,0)
        (p,⟨j.val+1,by have := j.property; omega⟩,Bottom.child i true,0)

theorem formUnary (p : Position) (j : Bottom.Row) (i : Bottom.Site) (k : Bottom.Degree)
    (lt : k.val < (Bottom.cap j).val) :
    form (p,j,i,k) =
      .unary (p,j,i,⟨k.val+1,by have := (Bottom.cap j).isLt; omega⟩)
```

At a typed index the positive branch is forced. The two cap functions
use identical intervals with breakpoints 4, 8, 32 and 44. The top
row uses chainLen 35 instead of the stored digit bound 13. At a
lower cap the seed test fails by the row, the unary comparison is
irreflexive and both pair conditions hold. Strictly below a cap the
degree is below 35 since all caps fit in Fin 36. The seed test thus
fails and the unary branch applies. The extra zero in asNodes is
unreachable by these typed reads.

ReaderInstalledIndices2752 transcribes the index and call-shape
lemmas. Queue verification pending.

## 31. The installed table realizes the forward equations

```lean
def privateLab (sk : SecretKey) : Lab :=
  ⟨sk.toNat / 2^128,by have := sk.isLt; omega⟩

theorem Genuine.equations (g : Genuine H sk u) (A : Accepted) (p : Position)
    (head : (Unpack.tag A).toNat = 231 + p.val * 2^8) :
    Equations H A (Unpack.node (privateLab sk).val).lo
      (Unpack.node (privateLab sk).val).mid (asNodes u p)
```

Use the typed indices of §30. Each column in range gives a Site by
width_max. At row 45 degree 35, privateLab is exactly the first
operand of seedCell. Its third limb is zero since the high half of
the key is below 2^128. Apply unaryDeep with deepTag and then the
seed equation of §29.

For row j below 45, replace chainLen by the typed cap. Both entries
of childrenAt are asNodes_read at degree zero for Bottom.child false
and true, respectively. Their indices agree definitionally since the
Boolean increments are zero and one. Apply pairDeep with deepLane,
then use formPair and Genuine.pair.

Strictly below the cap, k and k+1 both fit the degree type. Apply
asNodes_read to each. The physical input radix at k+1 is 135 exactly
when j = 45 and k = 34. Thus unaryDeep with deepTag followed by
formUnary and Genuine.unary gives the remaining equation. Combining
with §25 evaluates the physical marks without a choice of table
depending on the completed run.

## 32. Header of the physical node table

```lean
def deepPosition (A : Accepted) : Position :=
  widen (Physical.packed (RingDigits.positions A))

theorem deepHeader (A : Accepted) :
    (Unpack.tag A).toNat = 231 + (deepPosition A).val * 2^8
```

The memory view at 4320 joins the four coordinate words at offsets
0, 9, 19 and 28. Their ranges are 512, 992, 512 and 412 respectively.
Thus the partial sums are below 2^9, 2^19, 2^28 and 2^37. At each
join apply §27 joinAt with the previous partial sum in the low bits.
The upper coordinate fits in the remaining width so its modulus drops.
The result is the expansion of Physical.packed. Finally commute the
OR in Unpack.tag, put 231 in the low byte and apply joinAt once more.
The coordinate fits in the remaining 56 bits. This supplies the
header premise of §31 without any assumption about the endpoint.

ReaderInstalledRealize2752 and ReaderInstalledHeader2752 implement
Genuine.equations and deepHeader. Queue verification pending.

## 33. Numeric low fields at the isolated seek

```lean
def lowNumber (A : Accepted) (V : Nodes) (i : ℕ) :=
  if i = 1 then RootWords.amount (V 45 (active A 45) (Forward.value A 46+13))
  else RootWords.amount (V (i-2) (other A (i-2)) (Forward.value A (i-2)))

theorem Reached.low (done : Reached A V 0 t) (out : Row2.Output t v d)
    (kept : KeptCopy v a) (fixed : FixedHead a b)
    (i : ℕ) (hi : i = 1 ∨ 4 ≤ i ∧ i < 48) :
    (triple b.mem i).toNat = lowNumber A V i
```

The lane order in triple is high, middle, low, hence its natural
value is RootWords.amount of ordinaryNode at the packer address. This
uses the two append formulas with disjoint shifts by 128 and 64.
Apply FixedHead from the isolated seek back to the actual seek,
then KeptCopy.inputs.triple back to the copy endpoint. For field 1
use Row2.Output.field, copyWords, and the final guard of §25.
For 4 through 47 set j = i-2, so 2 ≤ j ≤ 45. The destination is
Row2.dst .siblings (j-2) and the source is cell (j+1) by cellSlot
and slot_source. Apply copyWords and Reached.marks at j. The only
uses of b are in the equality proof. The function lowNumber needs
just the accepted digest and the exposed node table.

ReaderInstalledLow2752 implements the low fields. It uses fromWords
for the two append identities, then recombines the three quotients
using the 192-bit bound. Queue verification pending.

## 34. Keep the same paid front and forward descent

Use ForwardCopiedLog for CopiedLog with the descent field replaced by
ForwardDescentLog. Define

```lean
def ForwardStored (h : Hash) (p : Place) (entry s u : MachineState) : Prop :=
  Seeded entry s ∧ ∃ z, RingRows.Twin.ForwardCopiedLog h (height p).value.toNat s z ∧
    KeptCopy z u

theorem firstSeeksForward (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) :
    ∃ s a b, Front x d w y u s a b ∧ ForwardStored x.h x.p x.entry s a
```

Refine the constructions of clearLogged, loggedSearch, paidLogged and
firstSeeksLogged in separate modules. Use descendForward on the very
same metadata run. Its projected Descended, stamps and bound allow the
same rowsTraced and copied proofs, retaining the forward log at the
left copy. At search entry, ring.extra preserves both seed lanes from
old, and the scan carries them from entry. Keep their composition as
Seeded entry s. The first seekHeaders on the left already supplies
KeptCopy from the left copy. The paid construction instantiates entry
by LogCap.tailEntry sk m, which is definitionally x.entry. At history
and the final front constructor retain this same witness alongside the
traced search. This gives a simultaneous existential, without asserting
that every witness of Front already stores this additional data.

ReaderInstalledForwardClear2752, ReaderInstalledForwardSearch2752 and
ReaderInstalledForwardStart2752 carry the same forward witness to the
paid seek. Queue verification pending.

## 35. The paid seek realizes the low fields

```lean
theorem ForwardStored.low (log : ForwardStored x.h x.p x.entry z a)
    (f : Front x d w y u z a b) (launch : Launch x d w)
    (r : Retained x d₀ w₀ z₀ s i) (g : Genuine x.h x.sk U₀)
    (n : ℕ) (hn : n = 1 ∨ 4 ≤ n ∧ n < 48) :
    (triple b.mem n).toNat = lowNumber r.a (asNodes U₀ (deepPosition r.a)) n
```

At x.entry, transfer the initial state by legacy_initial and use
StartupGuard.initial_inputs.key at indices 2 and 3. The extracted
words are the low and middle limbs of privateLab, by division at
128 and 192 bits. Seeded preserves them up to z. Ordinary.outside
at 16 and 24 preserves them through metadata installation. In the
witness from §34 replace the physical height by Forward.depth via
depth_eq r. Use params r f launch at the witnessed metadata state,
and apply §31 with the header from §32. Now §25 supplies Reached at
the very same copy source. Its low theorem (§33) uses the witnessed
output and kept-copy facts and f.pair.fixed. This works for each
retained callback of the paid attempt and requires no assumption
about what happened to its later selected menu fields.

ReaderInstalledPaidLow2752 transcribes Paid.privateWords and
ForwardStored.low. Queue verification pending.

## 36. Fill the low fields before routing tickets

```lean
def Values.fillLow (v : Values) (u : Loc → Lab) (A : Accepted) : Values :=
  { v with saved := fun j hj => if j < 48 then lowNumber A (asNodes u (deepPosition A)) j
    else v.saved j hj }

def fillLow (u : Loc → Lab) (get : Lookup) : Lookup := fun p q =>
  if ok : Uniform2752.Digest.good (BitVec.ofFin q.2) then
    (get p q).map (fun v => v.fillLow u ⟨BitVec.ofFin q.2,ok⟩)
  else none

def LoggedAt (x : Paid) (s : MachineState) : Prop :=
  ∃ d v y u z a b t, Front x d v y u z a b ∧ Launch x d v ∧
    ForwardStored x.h x.p x.entry z a ∧ Held a b s t

theorem LoggedAt.link (log : LoggedAt x s) (out : ReturnedOffer x s i)
    (r : Retained x d v z s i) (g : Genuine x.h x.sk U₀) (data : Values)
    (upper : ∀ j hj, 48 ≤ j → data.saved j hj = (triple s.mem j).toNat) :
    SavedLink ((data.fillLow U₀ r.a).row x.roots x.p) x.h s
```

The accepted digest is obtained from the ticket answer by the partial
parser. On the paid ticket it is r.a by r.digest and subtype equality,
so a previous hit maps to the updated record. All fields of Aligned are
unchanged definitionally. For the link use the full trace equivalence
of §18. At a low saved slot, unpack LoggedAt, apply §35 with this
retained record, and transfer by Front.lowSaved on its own Held witness.
No equality between the front in LoggedAt and a separately supplied
front is needed. The remaining slots are the given upper values.
Thus the lookup extension depends only on the installed labels and the
ticket, and the execution witness enters only the correctness proof.

ReaderInstalledFill2752 implements the ticket extension, preserves
Aligned and supplies the SavedLink implication. Queue verification
pending.

## 37. Upper saved fields from selected bank placements

An upper record carries a screened answer and the primitive cuts of
that answer. Use a total bank function with arbitrary defaults outside
those cuts. Only the specific cut below is ever read.

```lean
structure UpperMarks where
  answer : Layer → BitVec 256
  bank : Layer → ℕ → ℕ → Reveal.Record

def selectedDigit (l : Layer) (a : BitVec 256) (j : ℕ) :=
  if h : j < Attached.count l then
    decoded (parent l) a ⟨j,by
      have len : (layer (parent l).idx).plain + 9 = Attached.count l := by cases l <;> decide
      omega⟩
  else 0

def UpperMarks.cut (m : UpperMarks) (l : Layer) (j : ℕ) :=
  Attached.width l j - 1 - selectedDigit l (m.answer l) j

def UpperMarks.field (m : UpperMarks) (l : Layer) (j : ℕ) :=
  (OwnerCodec.bytes (m.bank l j (m.cut l j))).toNat
```

At a successful callback with this answer, selected_iff supplies drawn
and Completed.output identifies the loaded digit with selectedDigit
by the commutation of 8*j and j*8. For layer ht0 use the three words
starting at bank.one + 24*(43*j + cut), and for ht1 the three at
bank.two + 24*(54*j + cut). For ht2 use the split bank at index
Top.offset leaf j + cut with the leaf from address 0x1100 and the
third lane zero-extended from 32 bits. Call the resulting record
placed l t j cut. Define AlignedUpper m l t to require a completed
callback to t with answer m.answer l, status one, and equality of
m.bank l j (m.cut l j) to placed l t j (m.cut l j) for each j in
range. By the digit equality and the source formulas, this placed
record equals markValue l t j. Thus

```lean
theorem AlignedUpper.read (ok : AlignedUpper m l t) (j : ℕ)
    (hj : j < Attached.count l) :
    m.field l j = (OwnerCodec.bytes (markValue l t j)).toNat
```

This step proves the projection conditional on matching the selected
answer and placement. It does not assert an independent permission
to inspect a bank, or infer a bank from the eventual signature.

ReaderInstalledUpperMarks2752 transcribes the selected digit, bank
addresses and equality of each upper field. Queue verification pending.

## 38. Remove saved coordinates from the remaining supplier

Use a record Parts with upper : UpperMarks and the seven non-saved
fields of Values in §16. Let Parts.values copy those seven fields
and populate saved by the three cases n < 91, n < 112, and otherwise,
using upper.field on ht0 at n-69, ht1 at n-91, and ht2 at n-112.
The early placeholder is replaced by fillLow before any use. Define

```lean
abbrev Supply := Uniform2752.Digest.Place → TicketRow.Key → Option Parts

def assemble (u : Loc → Lab) (get : Supply) : Lookup :=
  fillLow u (fun p q => (get p q).map Parts.values)

theorem assemble_hit {get : Supply} {part : Parts}
    (hit : get x.p (ticket x) = some part)
    (out : ReturnedOffer x s i) (r : Retained x d v z s i) (head : KeptHead r)
    (log : LoggedAt x s) (g : Genuine x.h x.sk U₀)
    (agree : Aligned r part.values)
    (upper : ∀ l, AlignedUpper part.upper l (r.pr.first (Attached.lower l))) :
    ∃ data, assemble U₀ get x.p (ticket x) = some data ∧ Aligned r data ∧
      SavedLink (data.row x.roots x.p) x.h s
```

For a saved index at least 48, savedSlot implies 69 ≤ n < 134.
Each case of the definition subtracts its own offset. The resulting
index fits the count of that layer, and adding fieldOf returns n.
Use KeptHead.fixedMark followed by §37 to identify the stored number.
Hence §36 applies, giving all saved equalities and the actual trace.
The map on the partial lookup preserves absence and converts the
specified hit by fillLow_hit. Aligned.fillLow transfers the other seven
coordinates since none is altered by either saved computation.

ReaderInstalledParts2752 transcribes Parts.upperRead and assemble_hit.
It sets the placeholder below 69 to zero before fillLow. Queue
verification pending.

## 39. Project the remaining numeric coordinates from records

```lean
structure Pieces where
  upper : UpperMarks
  half : Reveal.Record
  quarter : Reveal.Record
  answer : BitVec 256
  bank : Fin 21 → ℕ → Reveal.Record
  ring : BitVec 32
  nonce : Fin 4 → BitVec 64
  tip : Fin 4 → BitVec 64 × BitVec 64
  path : Fin 36 → BitVec 64 × BitVec 64
```

For the owner read the winning bank entry at 53 minus the digit
decoded from answer in each of the 21 columns. Convert each record
by OwnerCodec.bytes and toNat, including the opposite half and
quarter. Take the selected quarter nonce as a 32-bit word, and the
four leaf nonces as zero extended words. For each tip use HT3.value
on the two limbs divided by newCT of that layer. For each ordinary
sibling use HT3.value without division. Reject if any sibling is at
least 131 times 2^120. These operations define Pieces.parts : Option
Parts without consulting a machine state. The bank can default away
from the single selected index of each column.

For r a retained callback, let u be the tip state in Retained.reads.
Require Matches r q to identify q.half and q.quarter with the records
at the two opposite pointers in u, q.answer with the answer at the
owner query, q.bank at each specified cut with the three words
starting at 0x800000 + 24*(54*j + cut) in u, q.ring with the word
at quarter u + 48, q.nonce with HeadTrail.nonces, the values of q.tip
with HeadTrail.labels and q.path with sibling r. Then

```lean
theorem Matches.project (matchAt : Matches r q) :
    ∃ part, q.parts = some part ∧ part.upper = q.upper ∧ Aligned r part.values
```

The rejection test passes because r.source at the actual earlier
source identifies each computed sibling with r.o.val, which satisfies
r.o.small. All remaining equalities are direct by unfolding collect.
In the bank case substitute q.answer before matching winningMark.
This is the numeric projection step. Identification of placed records
with the selected menu and upper records is a separate obligation.

ReaderInstalledPieces2752 transcribes the partial numerical conversion,
including the check on all 36 sibling values. Queue verification pending.

## 40. Forgetting the extra marks

For the first seek use a single witness throughout. The strengthened trace
supplies the ordinary row hypotheses of the receipt argument by projection.
These are the four implications (all indices universally quantified).

```lean
ForwardLine h d j n s i t → Line h d j n s i t
ForwardRowWay h d j s t → RowWay h d j s t
ForwardDescentLog h d j s t → DescentLog h d j s t
ForwardStored h p entry s t → StoredLog h p s t
```

Induct on the column list. Zero stays zero and a successor appends
the column from §22 after erasing its extra data. Preserve both boundary
states in the row turn, applying the first implication to the line
between them. Induct on descent, keeping the identity case and composing
each projected row with the projected tail. Finally drop the seed proof
and reuse the same metadata, descent endpoints, last output and kept
copy, projecting only the descent. All four maps preserve the endpoints,
so the ordinary row proof can use the very same front as the marks.

Transcribed all four projections in ReaderInstalledErase2752. Queue
verification pending.

## 41. Keeping the initial seek through a selected callback

The front in the outer prefix of ReturnedOffer and the one unpacked
from AtSelection are separately quantified. Even a marked outer front
does not provide Held from that front by projection. Instead strengthen
the success predicate of the existing receipt induction.

```lean
def LinkedSelection (x : Paid) (v t : MachineState) : Prop :=
  AtSelection x v t ∧ LoggedAt x v

theorem Front.linkedReceipts (f : Front x d w y u s a b)
    (launch : Launch x d w) (logged : ForwardStored x.h x.p x.entry s a)
    (ready : nextReady x d w .ht0 y u) (rows : OrdinaryRows x a) :
    receiptBudget x.h x.p (LinkedSelection x) s (model x y) 700000000 CYCLE_LIMIT

theorem paidSplitForward (x : Paid) (bank : TopBank x.old) :
    (∃ r t, FailedAt x r t ∧
      evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r)) ∨
    ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v
```

Fix the launch and its marked first seek before induction. At a successful
pair the current Held a b v right together with the fixed front, launch
and log witnesses LoggedAt x v. Pair this with the ordinary selection
on the same callback. On a veto move Held over the callback frames,
using equality of the counters and pads, and invoke the continuation
with fewer slots. Throughout the bucket loop carry this strengthened
continuation, including through reload and the indexed return. The deep
and tip transitions have no new success case. Prepending an owner walk
changes only the prefix length and costs, leaving both conjuncts fixed.
Thus the same strict rank decreases for seeking and fresh rows, and
the same initial bound applies. Prepend the two entry runs as before.

In the ring case use firstSeeksForward once and §40 on its log to get
the ordinary rows. The zero case and launch failure keep the original
failure proof. In the selected case pack the first conjunct into
ReturnedOffer using the given prefix split and keep the second beside
it. The argument uses no uniqueness claim about fronts or callbacks.

ReaderInstalledReceiptSelect through ReaderInstalledReceiptSplit specialize
the R9aPayment induction in separate modules. All use the shared generic
receiptBudget. Verification of the specialization is pending.

## 42. From a fixed table of pieces to a returned row

Keep the extra log through the second banked scan. In the successful
arm of §14 insert LoggedAt x s immediately after ReturnedOffer x s t
in both callbackAt and HitAt, calling the strengthened predicates
loggedCallbackAt and LoggedHitAt. Use §41 at the paid step. Failure
still supplies the same refusal and zero. On success neither the salt
calculation nor the read of the place changes, so the stronger hit
is at precisely the issued ticket.

```lean
abbrev Catalog := Place → TicketRow.Key → Option Pieces
def supply (get : Catalog) : Supply := fun p q => (get p q).bind Pieces.parts
def Placed (w : Trial Empty) (m : Message) (get : Catalog) : Prop :=
  ∀ (x : Paid), x.sk = w.sk → x.m = m → x.h = w.h → w.kept x.p →
    ∀ d v z s i (r : Retained x d v z s i),
      ReturnedOffer x s i → LoggedAt x s → Arrived x.entry x.h i → KeptHead r →
      ∃ q, get x.p (ticket x) = some q ∧ Matches r q ∧
        ∀ l, AlignedUpper q.upper l (r.pr.first (Attached.lower l))

theorem outputOfCatalog (d : w.InstalledAt b m pair tree)
    (scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (g : Genuine w.h w.sk U₀) (placed : Placed w m get) :
    OutputRows w (table pair w.kept (assemble U₀ (supply get))) m
```

For each output apply the strengthened hit, unpack the retained head
of its returned offer and specialize placement there. Project the pieces
by §39. The option bind succeeds and preserves the upper marks. Transport
genuineness by the key and hash equalities, then §38 gives both alignment
and the saved link. The two successful top scans have the same result.
Routing therefore installs this row at the issued key, and §16 gives
its sources. Package the original terminal and callback arrivals in
the visit. This leaves raw placement as a separate obligation on a
catalog fixed before the scan.

ReaderInstalledCatalog2752 transcribes the two logged scan lemmas
and outputOfCatalog. Verification pending.

## 43. Install the catalog once per member

Fix labels and a catalog on the member domain. Write

```lean
def catalogLookup (t : Member F T a D R) : Routed.Lookup :=
  Routed.assemble (labels t) (Routed.supply (get t))
```

Use routeRows rows (catalogLookup labels get) for the entire draw.
Define CatalogPrior by the same binders as LookupPrior for this draw,
replacing the final condition by

```lean
(∀ p, w.kept p → OrderAt w m (rows t).signing.pair p) ∧
Genuine w.h w.sk (labels t) ∧ Routed.Placed w m (get t)
```

Then under the book, message and scan assumptions of §17 we have

```lean
theorem ofCatalog :
    PriorEvidence (routeRows rows (catalogLookup labels get)) Q sites back inside
```

Indeed at a prior signing node recover the inverse member and apply
runMatch. The orders give live witnesses. Top agreement supplies a
returned tree and the fixed point gives the height and token constants.
Install with these witnesses. The menu active predicate equals trial
retention by trialKept, so §42 supplies exactly the second conjunct
of Evidence. Use this theorem in runGrid together with the same recorded
menu and coin equations as §17. The label and piece functions are
evaluated solely on the inverse member, including when multiple
columns have that same member.

ReaderInstalledCatalogGrid2752 transcribes ofCatalog and catalogGrid.
Verification pending.

## 44. Read a winning order backwards from the owner statuses

The one-sided Gate.owner lemma goes from a list win to a status.
For constructing an order from reached callbacks we need the other
direction, at the actual remaining budget.

```lean
theorem winOfStatus (c : Fin (newCT 0))
    (carry : (s.getMem 0x18f0).toNat = c.val) (small : pad s < 14)
    (step : status s (f x) = 1 ∨
      (status s (f x) = 0 ∧
        lost (strictHit c) (matchOffer c) f xs (14-(refusals s (f x)).toNat) = false)) :
    Wins c f (x::xs) s
```

Use Gate.tests at level zero and rewrite the carry to the observed
memory value. Write d for drawn, e for screened and r for the current
pad word. At positive budget lost is false immediately on d and e.
If d fails, status is zero, refusals stay at r and lost recurses on
the unchanged budget. Otherwise d holds and e fails. Status cannot
be one, so the second alternative provides the tail at the incremented
pad. Since r is below 14 there is no wrap and this is exactly the
predecessor budget consumed by lost. The argument concerns status.
A successful exit must separately exclude a veto to use the order.

ReaderInstalledWin2752 transcribes reversePlay and winOfStatus.
Verification pending.

## 45. A finite sequence of physical owner callbacks suffices

Fix the masked hash h, tree l, carry c and response f. For a step
from s through callback input u to return t and index x, record

* a prefix s to u of cost i, with pad and slots unchanged,
* positive slots, observed carry c and h (query u) = f x,
* a callback prefix from u to t costing at most 12265 and its Done.

Call this OwnerEvent h l c f s u t x i. Define OwnerSequence h l c f
on state, noncallback cost and index list by two constructors.
A selected event (x10 equal to one, Typed t) gives s, i, [x].
A resumed event with a sequence at t, b, xs gives s, i+b, x::xs.

```lean
theorem OwnerSequence.ordered : Ordered h l c f (OwnerSequence h l c f)
theorem OwnerSequence.fits (seq : OwnerSequence h l c f s b xs) :
    xs.length ≤ slots s
theorem OwnerSequence.wins (seq : OwnerSequence h l c f s b xs)
    (small : pad s < 14) : Wins c f xs s
```

At selection Done.selected_iff proves no veto. Resume has x10 equal
to 0x2000, so comparison with each exit leaves just status zero.
Thus the safety implication is vacuous on resume, the typed implication
is vacuous there too, and a selected step cannot resume. The two cases
give Ordered with remaining costs zero and b respectively. For fits,
apply debit to the singleton list using positive slots and add the
inductive tail bound. For wins, at selection use §44 directly. On
resume the refusal word remains below 14. Indeed if drawn but unscreened,
the contrary would force status four. Otherwise the pad is unchanged.
Apply induction at the return and §44 at the input, transporting through
Done.pad and the unchanged pad of the initial prefix.

Consequently, using the owner start and response in WinningOrder, a
prefix of length n to s with pad s = 0, slots s ≤ 1150000, n+b ≤
700000000, followed by such a sequence suffices. Use fits and
first_pass_room for the bound and wins at zero for the test. This
argument requires the real sequence ending in a typed selection. It
does not infer a first-pass win from an arbitrary successful signature.

ReaderInstalledSequence2752 transcribes the event sequence and
winningOfSequence. Verification pending.

## 46. Masked steps from actual owner prefixes

Let offerIndex u be the inverse of payload on the four consecutive
owner query words at offsets 2 through 5. It does not depend on a
proposed traversal order.

```lean
theorem OfferAt.packetEq (loc : OfferAt p u) :
    query u = OfferClass.packet 0 (digit p 0) (upperDigits p 0) (payload (offerIndex u))

theorem good.masked (run : good h ownerStop (.leaf p) s t n) :
    Prefix image (mask p h) ownerStop s t n

theorem physicalEvent (pre : good h ownerStop (.leaf p) s u i)
    (same : pad u = pad s) (credit : slots u = slots s)
    (more : count u ≠ 0) (carry : (u.getMem 0x18f0).toNat = c.val)
    (loc : OfferAt p u) (path : good h ownerStop (.leaf p) u t j)
    (bound : j ≤ 12265) (done : Done l u t (h (query u))) :
    OwnerEvent (mask p h) l c (response p (mask p h)) s u t (offerIndex u) i
```

For the first word the low twelve bits of the shifted tag are zero.
OR with four adds four, without overflow by the tag bound. The next
word is the packed position divided by 512. The least digit is below
512 and disappears, leaving the three upper digits. The next four
words follow by inversion, and later words are zero. To replay either
prefix open its actual trace and apply Issue.replay since projection
preserves every permitted reply. For Done itself use OfferAt.allowed
at the callback. Finally the packet identity identifies the masked
reply with response at the computed index. No comparison between the
two hashes on unobserved packets is needed.

ReaderInstalledPhysicalEvent2752 transcribes the index, mask replay,
and physical event lemmas. Verification pending.

## 47. A banked first payment at any chosen place

Fix a successful top scan and a message. For any digest selecting p,
replace only the answer at the first message query. Use the existing
SaltWire.reveal on the full hash, with no hiding. This is a proof
witness for a payment, never a test used to install a lookup.

```lean
def firstHash (sk : SecretKey) (m : Message) (h : Hash) (a : BitVec 256) :=
  SaltWire.reveal (tailEntry sk m) h 0 a

theorem firstPaid (m : Message)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (hit : pick (mark pair) a = some p) :
    ∃ x : Paid, x.sk = sk ∧ x.m = m ∧ x.h = firstHash sk m h a ∧
      x.roots = pair ∧ x.i = 0 ∧ x.j = 0 ∧ x.fs = [] ∧
      x.p = p ∧ x.a = a ∧ TopBank x.old
```

The changed query is a message by stream_eq and has tag three. The
seed is distinct by seed_ne, so recalculating index zero under the
modified hash gives the very index updated. Thus answer zero is a.
The top scan asks only common queries by root_common and its result
is unchanged by query congruence. Apply topAgreement, returned and
arrivedBank under this hash. At the banked first scan the history
is empty and excludes no place. The given pick therefore supplies
selectPhys. In dispatch_banked the skip arm contradicts this selection,
and in the payment arm option injectivity identifies the paid place.
Use the actual dispatch state for Paid and keep the startup bank.
For any p apply picked_at to obtain such an a. This proves no success
claim after payment, which can still fail at any rejecting stage.

ReaderInstalledFirstPaid2752 transcribes firstPaid and firstPaidAt.
Verification pending.

## 48. Return the order to the original hash

```lean
theorem firstHash_passed :
    Passed (S sk m 0 0) (firstHash sk m h a) p ↔ Passed (S sk m 0 0) h p

theorem firstHash_order :
    WinningOrder sk m (firstHash sk m h a) p sa a ↔ WinningOrder sk m h p sa a
```

Every permitted query avoids tag three. Hence the complete leaf masks
are equal by cases on permission, including at unqueried cells. Also
launch uses only common queries. The restricted top, suffix and branch
computations use only permitted queries for any incoming carry. Apply
query congruence to the top first, rewrite its carry in the suffix,
then rewrite the suffix carry in the branch. This yields equality of
the entire three results, not just their success bits. Substitute
in Passed. In WinningOrder substitute the mask, launch result and
branch carry before opening the existential. The same order and
callback data work in both directions. The changed message response
is never transferred as an owner observation.

ReaderInstalledFirstOrder2752 transcribes mask, launch, upper,
pass and order transport. Verification pending.

## 49. Discover the common carry at the final callback

Work on the model side of the paired search. Store the order backwards
from its selected event. The intermediate assertion is

```lean
def OrderTrace (h : Hash) (p : Place) (l : Tree) (s : MachineState) (n : ℕ) : Prop :=
  ∃ c b xs, (s.getMem 0x18f0).toNat = c.val ∧ b ≤ n ∧
    OwnerSequence (mask p h) l c (response p (mask p h)) s b xs
```

Here c has type Fin (newCT 0). The number n is the actual elapsed
length, an upper bound for the noncallback cost b.

* A selected callback of length j with its good prefix, Done, nonzero
  count, OfferAt, x10 equal to one and Typed return gives OrderTrace
  at its input with bound j. Selection implies status one, hence drawn.
  The stored target equals a remainder modulo newCT 0 and so determines
  a legal c. Apply §46 with an empty initial prefix and §45 hit.
* A resumed callback with the same prefix, count, location and Done
  hypotheses and a tail OrderTrace at its return of bound n gives
  OrderTrace at its input of bound j+n. Done.frame preserves 0x18f0.
  Use the tail carry, §46 with an empty initial prefix, and §45 next.
  Both callback cases use the measured j ≤ 12265.
* A good prefix of length i with StableWords and a tail OrderTrace of
  bound n gives OrderTrace at its start of bound i+n. The region
  preserves the carry and the quiet fields preserve slots and pad.
  Prepend the masked prefix to the first event, raising its cost by i
  and leaving every index unchanged. Both sequence constructors have a
  first event. Reassociate the cost in the resumed case.

This obtains one carry from the successful end even when no range
bound on a speculative input target has been supplied.

ReaderInstalledOrderTrace2752 transcribes the three order trace steps
and both prefix extension lemmas. Verification pending.

## 50. Keep the model order beside the physical receipt

For a fixed caller tree define orderBudget h p tree P s t L R by
receiptBudget h p P s t L R with the successful Typed w replaced by

```lean
Typed w ∧ OrderTrace h p tree t j
```

Here t is the original model state and j the exact model length of
that receipt. The retry arm is unchanged. A prepend with model prefix
of length k from v to t now needs just one additional premise

```lean
∀ n, OrderTrace h p tree t n → OrderTrace h p tree v (k+n)
```

Apply it to the success arm and copy the physical prefix split and
all frame and cost calculations as in receiptBudget.prepend. Weakening
changes neither trace. A paired owner walk has a StableWords proof on
the right, giving this premise by §49. A heap zero has no order to
produce.

For the paired callback apply goodTotal on both sides. Retry uses the
ordinary retry cuts. On selection, retain the right Done and x10
equation and the Typed proof from the continuation. Use OrderTrace.selected
with the measured right prefix. On resume use OrderTrace.resume with
the same measured prefix and the right Done and Resume proofs. The
credit drops are exactly those of stepReceipt. Thus this strengthening
requires no extra budget and no predicate about unseen callbacks.

ReaderInstalledOrderBudget2752 transcribes the strengthened receipt
operations. Verification pending.

## 51. A winning order on the very payment that returns

```lean
def PaidOrder (x : Paid) : Prop :=
  Passed (S x.sk x.m 0 0) x.h x.p ∧ WinningOrder x.sk x.m x.h x.p x.r x.a

theorem paidOrdered (x : Paid) (bank : TopBank x.old) :
    (∃ r t, FailedAt x r t ∧
      evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r)) ∨
    ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v ∧ PaidOrder x
```

In §41 replace the receipt budget throughout the induction by §50
at tree x.caller. Only the paired callback and owner walks build
successful paths. Use stepOrder and prependOrder there, and use
heapOrderZero for an empty heap. At first seek both budgets can be
666311421 because the fresh credits coincide and the initial bound
used on the left is shared.

At a ring cut the three upper successes are known. Apply Started.leaf_eq
to the clean calls from launchVisit in descending order, substituting
each actual carry into the next restricted stage. This proves Passed
since the three upper calculations ignore salt and digest, and identifies
the value passed to the model owner. Started.launch_eq identifies the
model startup state. Concatenate the model jump and the permitted run
to the first seek and replay under the mask. Its length is at most
33688580. At success the order has noncallback cost at most j where
j+84845 ≤ 666311421. Thus the two costs sum to at most 700000000,
including the single jump. FreshCounters gives zero pad and 1150000
slots. Apply winningOfSequence to obtain PaidOrder at this seek.

Convert the strengthened budget back to an ordinary receipt by pairing
PaidOrder with the selection before prepending the entry runs. This
avoids requiring the order to start before the counters are initialized.
The retry branch is unchanged. Unpack the result exactly as in §41,
with paidSplitForward recovered by projection.

ReaderInstalledReceiptSelect through ReaderInstalledReceiptSplit now
carry the model order and derive paidOrdered. The previous interface
paidSplitForward follows by projection. Verification pending.

## 52. Recover a winning order from any returned offer

```lean
theorem ReturnedOffer.paidOrder (out : ReturnedOffer x v t) : PaidOrder x
```

Use the endpoint comparison of ReaderPhysicalHit2752. Preserve the
selected offer and unpack the outer ring cut. The selected witness
gives Typed at the physical return, hence a dry pack to an issued
endpoint. Prepend the two pieces of the given split and the front
prefix, obtaining a complete run from the cut. From the very same
cut apply firstSeeksForward and §40, then the strengthened receipt
of §51. Its successful case already supplies PaidOrder. A retry
extends via ownerCut to an endpoint at 0x8ce8. Prefix.finish at the
sum of the two lengths makes the endpoints identical, contradicting
log_not_issued. This extracts a fact about x alone. It needs no
equality between the two existential front witnesses.

For any trial w and message m with top scan pair, suppose x has that
key and message, x.p = p and a returned offer. If x.h = w.h or
x.h = firstHash w.sk m w.h x.a, then OrderAt w m pair p. Identify
the root pair by top scan determinism (using §47 in the second case).
The selected predicate in Paid gives the pick. Transport both parts
of PaidOrder by §48 in the second case and keep the actual salt and
digest. No equality of startup states across messages is asserted.

ReaderInstalledOfferOrder2752 transcribes ReturnedOffer.paidOrder
and orderAtOffer. Verification pending.

## 53. Equality of carries from selected upper paths

Write base and chosen for the two model places of a layer, and let
the path place of the chosen model be the actual paid place. Then

```lean
theorem selectedResult
    (left : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (right : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs) :
    (result x l).2 = (true,readTarget (evalWithAnswerFn x.h
      (run x.v l (input x l) (chosenAt x.p l))).1)
```

The two finish lemmas identify each query trace with qs. Thus the
chosen trace is covered by the base trace. Apply Issue.trace_subset
and leaf_eval with the layer's indexing map. The decision is true
by the base finish and the stored target is the chosen run's target.

Now take the same hypotheses on a second payment y, using its own
trace and its own answers. Assume x.p = y.p, the chosen paths use
the same pairs d and SameCells l x.p t v d for their two returns.
Then (result x l).2 = (result y l).2. Rewrite the second chosen
path place to x.p. The two trails, reflexive pair equality, common
child links and the two sibling words supply Issue.Descent. Its
target equality applies to the two Lower.Output proofs from finish.
This argument uses no equality of the two total query traces between
payments, and makes no statement about equality of costs.

ReaderInstalledSelectedResult2752 transcribes selectedLeafResult,
selectedResult and selectedAcross. Verification pending.
