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
