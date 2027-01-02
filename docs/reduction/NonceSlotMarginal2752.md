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

## Seed marginal for the shifted rows

The `certificate_same` supplier takes the cardinality of a seed fibre
without fixing its salt. Use the same decoder and partition the slots with
seed `s` by their salt. A slot maps to its decoded salt and to itself in
the corresponding `(s,a)` fibre. The inverse forgets the salt index. The
equality defining the `(s,a)` fibre recovers that index in the right inverse.

Each part has rational cardinality `dk.N / (card S * card A)` by
`Marginal.fibre_mass`. Summing the `card A` parts gives `dk.N / card S`,
since both finite types are nonempty. These formulas are measured from
the decoder count and the posterior product marginal, with no numerical
denominator evaluation. Estimated proof cost is a finite sigma equivalence
and rational cancellation. This gives the required marginal for the seed
projection of the same posterior decoder. `QuarterShift.phiShiftEquiv`
supplies the table permutation on `PopulationScope.domain`, using
`quarter_book (PopulationScope.bank a Q)` for the book membership.

## Installed kernel arguments

The estimated adapter cost is one specialization of the posterior decoder
and its marginal. For a raw table, ordinary table and seed, compute the
same shifted table used by the fresh-row predicate. Feed that table to
`LogRows.decisions` with its installed `paidBase` and use `usable` on the
result. Read the observed message words from the ordinary table using
`PopulationScope.messages`. Use the carry of the normalized top pair on
`extend D ∅ (cleanTab shifted)`, with the same default pair as `scanInput`.
At each place take `Top.markFor` with its HT3 leaf index. `Top.token_lt`
provides the bound on the output of the carry. This is the constructor in
`ReaderTagLeafProjection2752.md`.

Quarter shifting and message splicing preserve `cleanTab` by
`cleanTab_phiShift` and `cleanTab_spliceMsg`, so they preserve the carry
itself. These equalities use identical normalized scan inputs. They do
not identify the actual installed scan on an arbitrary overlay with that
cleaned scan. For a fixed output seed, equality of the shifted decisions,
the carries and the observed message words gives equality of the kernel
weights. The first equality identifies usability and the decoder's
failure input. `extra_scan_fixed` gives the second from agreement on the
top-leaf and retained-scan reads of the cleaned hashes. The third follows
from agreement on the message coordinates. Reusing these read-set
lemmas has estimated cost of one specialization each. Establishing their
premises under the actual overlay remains part of the population proof.
Normalization and both marginals are inherited from the posterior product.
The installed scan scope and alignment with the tag and opening, and the
matching ordered population remain gaps.
