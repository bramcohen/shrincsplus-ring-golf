# Control at a successful endpoint

Use ReaderNormalizedStart2752 §3 at b4e60d4d9 and the existing
ReaderPhysicalReturn2752. In Count with the A5 Cache and
Attached.Route names open, define

~~~lean
def endpoint (p : P) (b i : MachineState) : Snapshot p :=
  ⟨height p,snapshotSize p,b,i,MenuMiss.header b,Finset.univ.filter (Hot i)⟩

theorem controlOfHot {p : P} {r s : Snapshot p} {i : MachineState}
    (l : r.Returns i) (u : s.Returns i)
    (hl : ∀ z, Hot r.after z ↔ z ∈ r.kept)
    (hu : ∀ z, Hot s.after z ↔ z ∈ s.kept)
    (covered : r.Covered) :
    r.present = s.present ∧ r.pick = s.pick
~~~

The endpoint Returns i by reflexivity in flags, links and roots.
Its kept test is filter membership. For control use l.same u.
Take the proof of SameFlags.member through SameFlags.pickEq
with hl and hu in place of hot_iff. In detail, compose the
membership equivalences at the two ends of the flag equation.
Apply this to each quarter and half slot. Transport the half
witness k at unchanged address and use hl on its membership to
apply the child equation for each bit. This transports linked
in both directions and hence present. For matchesPointer at a
half rewrite by the roots equation. At a quarter of side v use
covered at sector ⟨v.val,by omega⟩. The first part of the
resulting link supplies a live half slot at that pointer, so
the child comparison applies also here. Function extensionality
gives equality of matchesPointer, hence of pick by unfolding
its definition. The link comparison also transports Covered.

This is the common endpoint calculation only. A genuine completed
offer supplies a Realized snapshot by snapshotOfReturned.
The retainedAt predicate in ReaderPhysicalAvailable2752 chooses
a possibly different offer with agreement on permitted queries.
Its existential gives no identification of that receipt with the
right normalized endpoint. Use Returns at the same endpoint from
the physical comparison, and keep the validation of prefix reads
separate from this calculation.
