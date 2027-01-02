# Specializing the priced panel on reached histories

This corrects the arbitrary-history assertion in
SignLogInstalledGridSource2752 §6 for the installed definition
of tickets. Keep Signing.issue from ReaderInstalledPanel2752,
without a total salt selector on failed openings.

## 1. The equality needed

Consider a one-event history [issue m (some sig)] and o m = none.
Reading the successful annotations with a present ticket gives the
empty set. Installed.tickets reads the table at the salt of sig
and contains the decoded ticket at its decoded place, even on this
history. The two **ticket sets** differ. A primitive send from
that ticket also gives a release, whereas grantTicket precludes
any release from the empty set. This refutes the proposed proof
of equality by simple unfolding on all histories. It makes no
claim that the event is reachable or that every such release
changes a response.

Replace the panel hypothesis of Draw.replay_kept, keeping the
other binders and conclusion in SignLogInstalledGridReplay2752,
with the following run comparison. Write d for its displayed
split tape expression (substitute that expression into the binder).

```lean
    (panel : ∀ n ≤ Q-2-4,
      ((tag.panel.schemaAt H (opening (config g) r H)).service
        (Panel.suffix d) |>.machine (B.tree u)).run (B.labels u) n =
      Run (B.served u) (B.tree u) (B.labels u) n)
```

The syntax on the left means the machine of the specialized
service applied to B.tree u. Keep coupled_gridP and keep_done
unchanged. In the last lines rewrite the at_suffix conclusion
by ← tree and ← labels and then panel t.val t.isLt.le. Finish
with sync t.val t.isLt.le as before. No rewrite under an
arbitrary service argument is required. PanelData.sign itself
still holds for all histories by Signing.Match.panel.

## 2. One slot before the two array draws

Use the source order of ReaderSourceRows2752 §§2–3. Above a
tag b take v to be the actual exposed scan with its quiet proof,
identical at every selector index over the same leaf. Use the
private coins and public key of this leaf, x = Desk.labels on
Empty, the installed classifier on the annotated entries, and
TicketRow.panel rows shell. In shell put selector equal to the
whole fibre function indexed by b, back equal to the padding
background, grant constantly false and rule as below. The
unused shell payload may be constantly none. All of these are
fixed before sampling r,H. In particular the current opening
is an argument to the payload, never a field of b.

Let a be this PhysicalTag, pg the machine programs, q = Q−2.
Choose zSlots (some b) = a.slot pg adv q. Thus s = a.tag pg adv q
witnesses the existential in source_counts.active. The service
equation is rfl and Calm follows by PhysicalTag.calm with the
same programs and adversary, even for q below four. The none
slot is unused by this existential and may keep the original
fallback. The tree is pad padding 3115008 of the compiled
underCap adversary at these coins and pk by reduction. Install
this value as B.tree and the same empty labels as B.labels.
The game is exactly gameAt at this slot, which uses its scan
input, the failure at T.tagKey b and the supplied usable proof.
Use the same config in Signing, the source start r and the
decoded H. The required source compatibility equations are

    starts signing.salt = r
    signing.digest menu h = H
    h (msg l.1 l.2) = shell.selector (l,H l).

For the first use the salt placement, for the second unfold
digest at the third and use the selector fibre law with
the actual mark and held predicate as decoder. This requires
identification of the decoder with that predicate, separately
from the pointwise fibre law. Only positive copies are used.
Keep the same h on every nonframe query as the exposed background
and prescribed replies. In particular padding is a nonframe,
outside both deep and gates, with h padding = shell.back.

## 3. History invariant and rule

For each successful issue in es require an opening some (u,y)
with u the salt of the signature and y the Fin projection of
h (msg u m). Require no witness for absent issues. From the
annotated history decode by unpackEntry. Build the ticket set
from exactly entries with **both** a successful signature and
a present opening, using Draw2754P.read on the latter's digest.
On invariant histories this equals tickets by Set.ext. In one
direction use List.mem_map to recover the issue, then option
injectivity against its invariant witness. In the other insert
that witness and apply List.mem_map. The recovered list is
es.map (annotate o) by unpack_record. This equality uses the
event's message, so collisions or repeated issues cause no
ambiguity. Retain the full digest too for the qualifying upper
test, where the identical proof works before projecting to
place and ticket. Hence all ticket-derived releases, including
the hide map, are equal by substitution.

Define the shell rule on nonframe queries by this decoded list,
using the fixed nonframe data in the installed rule. Use the
same defaults on invalid entries. For deepAt some, location,
kind, gen, U and D agree by the nonframe data and miss agrees
by availability. For none and Form return the common background.
For the remaining queries use gateOther. Decode domains coincide,
and the four answers agree by the common recorded predicates,
upper releases, quarter zeros and availability, middle candidates
and hide map. No gate returns the common background. At padding
and frame use the two exceptional branches of Panel.schemaFor
directly. SitePlan.outside and the gate Clear condition give
the same installed answer by rule, with Form harmless. At frame
use the third equation of §2. Padding uses back. On a skip the
same suffix tape entry is used by split_suffix at the same
length. This also handles malformed requests, since the split
was on the actual decodes.

Induct on n in §1 with the invariant on the common history.
Initially it is empty. The mask is unique on Empty × Coord.
A done step freezes. On ask the common history fixes cached,
and on a miss the preceding rule calculation applies. A read
adds no issue. On sign, the grant functions are equal by the
empty domain. By TicketRow.panel the payload on o m is exactly
Signing.issue after §2, including both none branches. A new
successful issue satisfies the invariant by ReaderVisibleGrants2752
§1. Old witnesses persist. These are exactly the cases of
Service.next. This proves the needed run comparison.

## 4. Pointwise payment

At obs i = (r,H,d) use c from ServiceTag.bill, and c' obtained
by clearing otherBad. Define pay at this tagged copy as the sum
of rational tick fees on c' at Suffix.idx j over j : Fin (q−4),
plus the indicator of signal g c or s.suffixHit d c'. At none
take zero. Fees are nonnegative by ActionRate.Valid. Therefore
castQ distributes over the finite sum and the indicator addition
by ENNReal.ofReal_add and induction. Split the indicator and
commute the two summands. The resulting expression is exactly
terminalPay and hence bill. This proves the active inequality
by equality, also for an empty suffix. It requires no reachability
or keep premise. Together with ReaderSourceRows2752 §3 this
proves source_counts for these slots and charges. The reached
comparison is used only to compare the separately estimated
physical path with these ticks.

## 5. Decoder identification at both failure thresholds

Use the namespace and opens of Uniform2752FinalPOuterDecoderP,
and open Uniform2752.Digest.Payment for installed. A convenient
exact form allows any carry factoring through place.

```lean
theorem decode_place (v : Wide.Scan2754P.Input installed)
    (f : Failures) (live : usable f)
    (token : Uniform2752.Digest.Place → Uniform2752.Digest.Token)
    (ct : ∀ p i r d j, v.t p i r d j = token p)
    (a : BitVec 256) :
    decoderP installed v f a =
      (Uniform2752.Digest.pick (fun x => token x.1) a).bind
        (fun p => if p ∈ Census.keep f.leaf f.branch f.suffix f.top
          then some a.toFin else none)
```

Use the same installed point in both types, or substitute the
point by extensionality as in read_pick. Split strong f.
In the positive branch reduce postedMasked.m.allowed to
Census.keep of the four fields. In the negative branch use
live in the second test and expand Wide.Scan2754P.good.
Wide.data live is ofFailures with s definitionally this same
keep. Search.bare.allowed is univ by extensionality and
simplification of the four empty sets. In the latter branch
retain the external test of membership in s. Now unfold
screened and numberOf. Split good a. On failure both
Draw2754P.check tests are false, so the default read in the
wide case is irrelevant and both results are none.

On acceptance write A = ⟨a,ha⟩ and
z = DigestP.layout installed ⟨a.toFin,ha⟩. Rewrite check
and read using dif_pos ha. The equality tested by check is

    z.2.2.2.2.1 = v.t z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.2.

By ct the right side is token z.1. The left side is
(Uniform2752.Digest.layout A).2 by reduction. In the notation
of ReaderVisibleGrants2752 §6 this is h, the low remainder
modulo 75723 of the split field. The order permutation keeps
it as the third Aux coordinate. Apply layout_eq to z.1.
Both cases now test the same token equality and keep membership
as pick followed by the displayed bind. Split these two tests
and simplify decide, conjunction and Option.bind. This proves
the pointwise equality, including the wide case with top
failures.

For the exposed node pair use token p equal to the bounded
Top.markFor pair p.2.2.2.val of SignTopTokens. Set v.t to the
displayed constant-in-auxiliary-arguments carry and v.oth
to pure false. This gives ct and quiet by reflexivity. Use
keep membership for menu.active, so held is its decision.
At each l substitute a = selector (l,H l). The support of
the fibre gives decoderP installed v f a = H l. Applying
decode_place in reverse after the message placement proves
the digest equation in §2 by funext. There is no appeal to
equality merely in distribution.
