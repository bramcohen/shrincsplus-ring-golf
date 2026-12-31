# Prior evidence on a matched ordinary table

Work at `0254befc1` on `bramcohen/astra-w22-nonce` with the ordinary
table parameter of [TransportedMember](TransportedMember2752.md).
The return relation is built at the matched table before installing
the selector. It quantifies over trials, so its definition needs no
evaluation of the installed run. Here is the local lemma in the
namespace of Uniform2752NonceReturnRelation, using also the opens of
ReaderInstalledRunGrid2752.

```lean
namespace ReturnChoice.Source
theorem matchedPrior {V Ω : Type} {D : Finset Query} {N : ℕ}
    (s : Source V) (r : Signing)
    {B : Draw Ω Empty V N D} {ω : {o // B.usable o}} {i j : Half}
    {w : Trial Empty} {n : ℕ}
    (x : (s.install D r).Match s.menu s.hash w B ω i j s.seed)
    (point : w.P = point2752) (saltEq : r.salt = s.salt)
    (coeff : TopReplay.CoeffAt w.sk s.raw w.h)
    (scan : (evalWithAnswerFn w.h (Top.root Top.scanFull w.sk)).getD (0,0)
      = s.pair)
    (act : w.Active n) (sign : IsSign w.p w.tree w.x n)
    (ok : Salts (s.returns D) ∧ BytesAgree (s.returns D)) :
    (s.install D r).PriorNode w n
end ReturnChoice.Source
```

By SignedRow.activeTop applied to act, sign and scan, the full scan
is some s.pair. Source.install leaves salt unchanged, so saltEq is
also the salt equality for the installed signing record. Apply s.fitted
to x, point, this equality, coeff and the full scan. Apply s.prior to
that result, ok.1, ok.2, r and n. Neither prefix agreement nor a time
bound occurs in this lemma. They are available when specializing it
to PriorEvidence.

## Commutation of the two row updates

For fixed D and s let I update only the signing field of a SignedRow
by s.install D. Let P denote scanRows with the table parameter, keeping
rules and hb fixed. For a family of sources s t use I pointwise with
that same family on both sides. Then

    P (I rows) t = I (P rows) t.

To see this, scanInput sets pair using the raw and ordinary tables.
Its keep and fixed extensions depend on those tables too. That update
of pair commutes fieldwise with updates of selector and rows. The
following checks justify commuting I through the remaining operations.

1. poolInput computes rules from raw and coins. ordinaryVector reads
   the seed and ordinary hash. Neither changes. grantInput recomputes
   hide from profile, cap and that hash.
2. initialVector uses the seed projection. Thus quarterExam uses
   identical vectors, proofs of success, packets and positions.
   examinedInput changes only the examined predicate inside input.
   Its dependent reads are built from the same vector on both sides.
3. vectorSource uses these requests for cache and extraRecorded.
   MenuSource.build sees the same input, cache, raw, table, profile,
   cap, hide and release. It replaces input without touching signing.
   Thus the output fields agree, including the installed signing field.

For compiled, rootCells and packetKey use pair and the ordinary hash,
and treeAt uses the same coins. The compiled input and SignedRow.menu
are unchanged. This last equality is for the menu **before** atHash
sets the service payload. The final service must use the installed
reply. In particular this argument never identifies the two run traces.

## Application to PriorEvidence

For each t take R = P rows t, C = compiled with the same table at
P rows and t, and set

    s t = ⟨C.menu, R.seed, extend D ∅ (tab t), t.val.2.1.1,
           R.signing.salt, R.signing.pair⟩.

Set rs = P (I rows). Fix a usable carrier, halves and an active
signing step in the definition of PriorEvidence for rs. Choose t by
indexAt **on rs**. By commutation its signing record is exactly
(s t).install D R.signing. Its seed is R.seed. The preceding compiled
projection equality makes the matched runMatch for rs exactly x in
matchedPrior. Its trial point is point2752 by construction. The raw
ticket gives installedCoeff on that same draw. scanOfMembers on
I rows gives scan, since the installed pair is unchanged. Apply
matchedPrior with r = R.signing and the two agreements for s t.
Abstracting the carrier, halves, usability, step, bound, agreement,
activity and sign gives the required PriorEvidence. This is the input
to advance in [SelectedWriter](SelectedWriter2752.md).

If the two agreements were proved at the matched ambient tuple, first
substitute the joint tuple equality of TransportedMember in the whole
source constructor. Congruence then identifies the entire returns
relation, including the quantified Fits predicate. Substitution in
Salts and BytesAgree gives ok. Agreement at the old unmatched table
alone supplies no such equality. The proof leaves the two actual
agreement suppliers in §5.6.1.4.5–6 and the matched construction
hypotheses open.
