# Matching tickets and resampling tables

Review of ReaderPoolLaw2752 §§3–4 and 12–13 at 8980ad416,
ReaderJointAssembly2752 §§2–3 at 93e7061c0 and NonceCylinder2752
at 40047e9e7. Assume the joint source law and stability suppliers
stated there.

## 1.1.1.14.5.1

For each pair b of raw and private ticket indices the old and
decoded live counts are the same fraction of the same finite
fibre. Subtract from its cardinality for the two false counts.
This includes empty fibres. Choose equivalences e(b,l) of the
old and fresh subtypes for each Boolean l. At x use e(base x,
old x). At y use the inverse of e(base y, fresh y). Each map
lands in the subtype specifying both indices for the reverse
call. After substituting these two equations the composites
are identity by the equivalence laws. This permutation preserves
indices even when different tickets decode to equal values.
Extend it by identity on all independent factors.

## 1.1.1.14.5.11.9 and 1.1.1.13.3.8.10.2, .5

Construct the forward law with the private decorations before
taking the conditional law at b and the ordinary table h. The
prefix and suffix tapes are independent of the interval index.
At an old live member u read the matched row e = π u.val.
The interval containing its index has positive length, so the
decoded point has base b and table h by the support condition
of the kernel. Its live label follows by matching. Thus the
table is exactly e.2.2.1, while the original raw and private
values agree with the matched ones by applying their decoders
to the preserved indices. This gives the joint equality in
[TransportedMember2752](TransportedMember2752.md) before any
dependent substitution. Inverting the reindexing uses π.symm
on e, never a new choice of a point in its fibre.

Use the leaf and selector index of this point for the logged
slot and its selector. The scan at this leaf is fixed before
the selector, and the option argument supplies the frame.
Hence this is one record and one service before introducing
either column. The old live predicate at e is not used.

## 1.1.1.14.5.5

Start from the full ticket count at fixed coin and column.
Sum out the interval index using its multiplicities. For a
reduced branch keep its weight and all permitted copies but
forget unused completions. By the coarse cylinder law each
completion has the same conditional mass. If the final free
set A is contained in the coarse set B, changing on A stays
in that cylinder by overlay_compose. The physical stability
premise preserves the live test and A. Sum the contributions
for fixed A to get the stability inequality of NonceCylinder.
Branches absent on the left have nonnegative contribution on
the right.

On the pair of full tables (h,z) swap precisely the coordinates
in A. A second swap is identity coordinatewise. The first
projection is overlay A h z. Apply stability again with the
swapped pair to obtain equality of weights. Change variables
in the double sum. The test now uses h alone, leaving the
cardinality of the second table as its factor. Sum over masks
and bound the live contribution by the unrestricted original
count using nonnegativity for the indicator test.

This involution acts on the table pair in the weighted sum.
It need not fix an observed tag. For one free Boolean coordinate
with uniform h and tag h, the pair (false,true) swaps to
(true,false), outside the original tag fibre. The matched
permutation on tickets and this swap have different domains.
