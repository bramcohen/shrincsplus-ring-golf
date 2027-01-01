# Transporting room to the installed carrier

Use SignLogInstalledGridColumn2752, SignLogInstalledGridCarrier2752 and
ReaderInstalledExpanded2752 at `0254befc1` on `bramcohen/astra-w22-nonce`.
This is the Pool route in ReaderPoolLaw2752 §§3–4 at `cb53a0247`.
It uses the actual expanded carrier directly. The reference-row route
in [RowExchange](RowExchange2752.md) is a separate conditional result.
No identification of these two finite types is assumed.

## Restrict only the source of the injection

In the namespace and opens of SignLogInstalledGridColumn2752 use

```lean
variable {E K V : Type} [Fintype E] {live : E → Prop} {D : Finset Query}
    (P : Template K V live) (coins : E → Coins)
    (original : E → Half → Half → Tables D)

theorem prescribed_of_transport
    (sample : Half → Half → E → Tables D → Tables D)
    (law : ∀ i j c (y : Tables D),
      Fintype.card {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c,y)} =
        Fintype.card {e : E // (coins e, original e i j) = (c,y)} * Fintype.card (Tables D))
    (move : {e // live e} ↪ E)
    (coin : ∀ u, coins (move u) = coins u.val)
    (aux : Half → Half → {e // live e} → Equiv.Perm (Tables D))
    (placed : ∀ i j u z, sample i j (move u) (aux i j u z) =
      overlay (P.mask i j D u) (P.fixedTable i j D u) z) :
    P.prescribed coins original
```

Fix i,j,c,y. Use cylinder_count with H = Unit, simplify the factor
card Unit and rewrite the right side by law in reverse as in
ColumnLaw.prescribed. On the resulting left fibre, write the
underlying triple as (e,z,()) and its live certificate as h.
With u = ⟨e,h⟩ send the point to (move u, aux i j u z).
The membership proof is Prod.ext of coin and placed followed by
the original membership equality. For injectivity, equality of first
projections gives equality of the two live subtypes by move.injective.
Substitute this equality **before** using injectivity of the common
auxiliary permutation on the second projections. Unit coordinates
then agree and subtype extensionality finishes twice. Apply
Fintype.card_le_of_injective. No dead-row image and no preservation
of the original table at an individual index enter the proof.

## Applying it without changing the outer predicate

Take E = Rows T a D R and live = eligible F T a D R. Let π be the
single permutation of ReaderPoolLaw2752 §3, preserving the raw and
coin tickets and satisfying fresh (π e) ↔ live e. For a fresh template
Q define P by precomposing layer, tree, labels and gate with

    u ↦ ⟨π u.val, (membership u.val).2 u.property⟩.

Use Q.hd and Q.hk at this member. In particular the layer and tree
are reindexed once for the entire row. Set move u = π u.val,
injective by π.injective and Subtype.ext. Take aux constantly the
identity. If the fresh experiment satisfies ColumnLaw Q coins original,
use its sample and law. Its live_eq at the displayed fresh member
is the placed hypothesis by reduction of Template.mask and
Template.fixedTable. Its law is used with the original right side
unchanged. More generally the theorem permits a different auxiliary
permutation at each live row and column if the physical refill uses
a different enumeration of the independent table.

Apply room_of_prescribed at n = Qbudget − 6. With rep and nonempty
finite R, apply Template.realize and retain its actual witness back.
Set B = P.expanded n back. Use P.fibres n back with the returned
physical witnesses in Draw.physical_transfer. This gives the stated
logWin bound for B.score under the domain, completeness and coverage
hypotheses. Use carrier_count with the original eligibility law for
the count binder, as in Template.carrierTransfer. Keeping back visible
lets the installed trials use this very draw. The same P determines
P.spare, flatten and link throughout. The inverse on live members
uses π.symm and the reverse membership implication.

## What must still change in the installed supplier

The abstract template pullback is insufficient if one simply writes
rows u = freshRows (π u). In SignedRow.prepare the call to atHash
still reads u.val.2.2.1. The matching permutation preserves the raw
and coin tickets but can change that ordinary table. For example,
keep both tickets constant and interchange two ordinary tables
differing at one query with both rows live. A preparation that reads
this query distinguishes the two. Thus the transport equations do
not imply preservation of that read.

Instead pull back the prepared datum, including the hash argument,
or prove the placed hypothesis directly. At the matched member use
the same transported table for service preparation, member scan,
ordinary vector, digest and lookup. Prove the corresponding installed
visit and trial identities there. The injection does not establish
these interface obligations or the full unfiltered law. In particular,
the latter still needs the joint seed, salt and ordinary law of
ReaderPoolLaw2752 §§9–10 and the normalized header permutation of
NonceColumnAudit2752 §2 at `e10bcd73c`.
