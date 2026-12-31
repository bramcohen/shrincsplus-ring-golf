# Direct cache columns for a validated owner

Use ReaderNormalizedStart2752 §3 at b4e60d4d9. One ordering
detail matters for transcription. Finset.toList in the old
Block.values has no increasing-order guarantee. Use
Finset.sort (· ≤ ·) uniformly for the new columns when adopting
the increasing-order convention. A fixed toList also works for
membership and comparison if both sides use it, but the two
orders must not be equated by reflexivity.

Work in Count with the opens of Uniform2752NonceIndexValues.
The following replaces indexDecoded for the synthetic columns.

~~~lean
def column {p : P} {t : Fin 6} (S : Finset (Rank p t))
    (v : Rank p t → Alphabet) :=
  (S.sort (· ≤ ·)).map (fun i => wireLabel (v i))

theorem columnIndex {p : P} {t : Fin 6} (S : Finset (Rank p t))
    (v : Rank p t → Alphabet) :
    ∃ e : Fin (column S v).length ↪ Rank p t,
      ∀ j, e j ∈ S ∧ (column S v).get j = wireLabel (v (e j))

theorem columnEq {p : P} {t : Fin 6} {S T : Finset (Rank p t)}
    {v w : Rank p t → Alphabet} (same : S = T)
    (eq : ∀ i ∈ S, v i = w i) :
    column S v = column T w
~~~

For columnIndex let l be the sorted list. Its membership is
exactly S and it is Nodup since its multiset is S.val. Map j
to l.get at j.val, transporting the bound by length_map.
Equality of these ranks gives equality of the transported
indices by List.nodup_iff_injective_get, hence equality of j
by Fin.ext. Use List.get_mem for membership and getElem_map
for the label. For columnEq substitute T and use map congruence
on l via its membership theorem. Neither proof requires the
labels to be distinct.

At a successful observation with snapshot r and focused hash g,
take S(o,t) to be univ filtered by r.present o t, and
v(o,t,d) = vectorAt p Z₀ g o t d. At a decoded Block.Column
(o,t,d) use column S v and (r.pick o t).map (wireLabel ∘ v).
For an undecoded slot or a missing observation use ([],none).
Use Block.lookup_at's position_inj argument to dispatch by
packed position. Compare two successes by columnEq and equality
of picks. For the latter, pickExists on the left Covered proof
gives some i and i ∈ S, so the value comparison is needed only
there. The same i and list membership under map give chosenMem
for any decoded column. For Extracts take columnIndex and drop
its first conjunct. In the empty case take owner zero (positive
owner count by the three widths), sector and step zero and
the unique empty embedding. This last case includes a variable
site outside the owner's range.

The rank at step d is always evaluated at vector coordinate d,
where decode sets d = 7 − s.degree. Thus the quarter operands
for a half at rank i use the two width children at step seven.
For each present half use the second conjunct of linked at each
bit to produce the corresponding quarter membership. Their
row-one degree-zero slots decode to those children by division
and remainder by four at sites 4*o.val + 2*t.val + b.toNat.
Hence both operands lie in their respective columns. Replace
linkedPair's two projectTriple equations by these two wireLabel
equations and keep the attach.product filter of Vectors.reads.
Filtering is valid even if different ranks share a label, since
the witness is existential and no rank is recovered by inverting
a label. For a unary read the positive-degree input column
already gives the entire attached list. In the half row this
includes degree one, the input of the last decrement.

This construction uses no Fill on the synthetic state. Agreement
with physical ranks on a reached success uses syntheticControl
plus the vector equations at present ranks. If comparing lists
with the older Block.values, first permute the rank enumeration
or use a common ordering on both sides. For request coverage
and the duplicate test membership and permutation suffice.
