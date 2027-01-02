# Computing masks from untruncated word laws (6.2.2.13)

Index the observations by an arbitrary type α. Write ids i for a
list of group identifiers at mask i and prof i t for the five pairs
and multiplicity for t. The actual Profiles argument is

    groups ids prof = (List.range 16).map fun i => (ids i).map (prof i).

Identifiers need not be the profiles themselves. Two different
targets may have exactly the same profile and different observations.

Let X c m be all observations at entering count c and extra count m,
with no exit cut. At every valid address assume weight ≤ volume,
and for each i below 16 let obs i c m t partition X c m up to list
permutation over ids i. Require the untruncated polynomial identity

    mass (emit B (obs i c m t)) 0 i = S(v) * E(v)^c * A(v)^m

for v = prof i t, B = 2^stride. Here S, E, A are seed, entering
and arrival factors from JointMaskSound. Include positive n,k,N,
after and the two profile bounds of JointStride in WordLaw.

    theorem wordTable {α : Type} (K : Consts) (M : MaskIn)
        (ids : Nat → List α) (prof : Nat → α → Profile)
        (X : Nat → Nat → List Atom)
        (obs : Nat → Nat → Nat → α → List Atom)
        (ok : WordLaw K M ids prof X obs) :
        masks K (groups ids prof) M =
          some (ideal K M (fun c m => trim M.after (X c m)))

Apply maskSound. Use seedFits for each image element. Apply
volumeFits before trimming, hence trimWeight after trimming. Map
congruence reduces the remaining equality to each i. Substitute
the untruncated identity under each remainder using W = B^(after+1).
Then groupTrim gives the required equality independently at that i.
Thus future work can use a target-by-target proof with ordinary
integer products and no packed arithmetic hypotheses.
