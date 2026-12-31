# Reuse of the upper packet proofs with member-specific releases

This shortens the upper comparison in NonceSplice2752 and
NoncePriorRelease2752. Use Uniform2752NonceColumnMenu,
PreColumn, UpperOrigin, UpperRows and Supplier on the W19
supplier branch at bca97ea84. No change to the installation
or the frozen release is needed.

## Two origins, one auxiliary view

In the namespace and opens of Uniform2752NoncePreColumn the
new comparison has this exact form.

~~~lean
theorem pairedView {I V : Type} {D : Finset Query}
    (raw : I → RawTable) (rel : I → History size → Query → Bool)
    {i j : I} {d e : Menu V} {h H : Hash} {p : P}
    (hb : Bank.book ⊆ D)
    (l : UpperOrigin (preBasis raw rel) i d h)
    (r : UpperOrigin (preBasis raw rel) j e H)
    (coeff : raw i = raw j)
    (same : ∀ q ∈ D, Away p q → h q = H q) :
    UpperMatch d { e with upperRelease := d.upperRelease } := by
  let e₀ := { e with upperRelease := d.upperRelease }
  have right : UpperOrigin (preBasis raw rel) i e₀ H := by
    refine ⟨r.operand,l.release,?_⟩
    intro q k ck
    change e.chainPacket q =
      UpperWalk.packet 0 (UpperWalk.mix (UpperWalk.rawRef (raw i)) H) q
    rw [coeff]
    exact r.packet q k ck
  exact upperPair (preBasis raw rel) i hb l right same
~~~

The key and decode projections of preBasis are constant. Only
the raw coefficient matters in its reference projection. The
actual right attachment is used before this lemma. No attachment
or Keeps for e₀ follows or is needed.

## Obtain both origins without altering UpperRows

Fix the final source, hb, Q, sites and back after poolReadout.
Write rs = sourceRows source hb. Let I be the type

    carrier rs Q sites × Half × Half.

For the **upper packet proof only** instantiate the parameter
base of beforeSource, fromColumns and upperAt with the identity
on I. Define rawI z = raw (base z) using the actual common
base of CacheEvidence. Define relI by the following classical
dependent test with B = installedDraw rs Q sites back.

    relI z :=
      if u : B.usable z.1 then
        (source (indexAt rs Q sites back ⟨z.1,u⟩)).release
      else fun _ _ => false

For the fields premise of beforeSource at z,u the first
equality is the memberRaw calculation in
ReaderPhysicalNormalizedSource2752. The second is just dif_pos
u and proof irrelevance. Apply beforeSource then fromColumns.
This gives UpperRows rs Q sites back id (preBasis rawI relI).
In particular upperAt applies unmodified, including the real
attachedExpanded, lastKeeps and upperTransport. Use it once
on each usable trial y,z. In pairedView above take i=y and
j=z and supply congrArg raw eq for coeff, where eq : base y =
base z belongs to CacheEvidence.agree. The two runTrial hashes
give exactly the same premise as there.

The identity index is private to the derivation of the two
origins. Keep the original base everywhere in the population,
including both applications of ev.agree. In particular do not
apply upperLocal with the identity index, since that would
require y = z. This derivation has no need to modify the
PreColumn, UpperOrigin or UpperRows statements or to copy the
recovery and transport inductions.

## Projection to the actual history

Combine the conclusion with the first five fields in the proof
of cacheOfSupplier. Only the upperRelease field of the auxiliary
menu changes, so profile, cap, point, activity and slotInfo
reduce to the right menu's original values. This gives MenuMatch
at the auxiliary menu. In Menu.release the arguments are point,
hash, profile and cap. Thus savedRelease for the actual menu
still gives the lower release equality used by MenuMatch.fields.
Use savedLabels at both actual attachments as in NoncePriorRelease.
An upper hit still requires the separate equality of availability
on the old history before the stop. This result supplies neither
global equality of releases nor a replacement for the earlier
issued-receipt proof.
