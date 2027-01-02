# Seed and salt coordinates for the full sampler (R.14.1)

Use DecodedKernel ker with output S × A × Y. For fixed b and h put
d = dk.dec b h and label i = ((d i).1,(d i).2.1). Suppose for each s,a

    ∑ y : Y, ker b h (s,a,y) = ((card S : ℚ) * card A)⁻¹.

The posterior product meets this hypothesis with Y = K × X × Option FibTab
by posteriorProductWt_seed_salt_mass for each b,h independently. U, decoder
and words can all vary with b,h. S,A,K,X are finite nonempty here.

The fibre over (s,a) is equivalent to the disjoint union over y of the
fibres of d over (s,a,y). Map a slot to its last component and itself.
The inverse forgets y. The last projection of d i = (s,a,y) ensures the
inverse law, including the dependent index. Hence the rational cast of
the fibre cardinality is dk.N times the displayed mass by dk.count and
distributivity. Multiply by card S * card A and use positivity, then
inject the natural numbers into the rationals. Thus the natural cardinality
is exactly k = dk.N / (card S * card A) by division of a product.
There is no hypothesis that dk.N is a prescribed denominator.

Choose an equivalence of each fibre with Fin k by cardinality. Thus

    slots b h : Fin dk.N ≃ (S × A) × Fin k

has first component label by reduction. Invert at (p,r) by taking the
underlying slot of the inverse equivalence at r in the fibre over p.
The right inverse follows by eliminating the equality label i = p and
proof irrelevance. For any type T of fixed tickets and reserved prefix
with base : T → B, map (t,h,i) to ((t,slots (base t) h i),h).
The inverse uses the inverse slots at this h. Thus b in the coordinate
system of NonceDirectLaw2752 can consist of t, S, A and the ordinal.
In particular no selector equality under a table shift is required.
