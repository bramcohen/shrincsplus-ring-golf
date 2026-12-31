# One logical input for the two physical seeks

W21.154 specializes NonceBuilderInputs2752 and NonceUpperAcross2752
on dfa1ce403. Use two Payment.Search witnesses with result register
one, the same layer and equal places. Give each its own Launch and
the CoeffAt and Scheduled clauses at common r and H.

Take Search.selected to obtain the call and archive. With entry.req,
kept and top this gives StageReturn for this very search, so
builderInputs supplies its seed, tree and bound. Apply Entry.commonBuild
under each side's own hash. Keep its builder, Shared and both ModelBuild
witnesses. The common tree follows by BitVec.eq_of_toNat_eq on the two
treeNumber equations after rewriting the place.

For the resulting I and J, define the comparison precisely by

~~~lean
def SameDomain (l : Layer) (I J : Inputs) : Prop :=
  I.tree = J.tree ∧
    ∀ f, f < leaves l → ∀ k, k < 9 → I.triple f k = J.triple f k
~~~

Compose the inverse of the left Shared tree field with Builder.tree,
the x11 equation and the inverse right Builder.tree, then right Shared.
Do the same for triples using builderAcross at each valid pair f,k.
Consequently any Shared l J v yields Shared l I v by transitivity
and the high-bit bound on I from the left physical Shared. Apply
this at the actual right output and within each right ModelBuild,
leaving every other witness unchanged. The result uses the same I
for the two physical calls and four models. There is no requirement
on either triple outside the valid indices and no transfer of the
builder query lists or physical hashes.
