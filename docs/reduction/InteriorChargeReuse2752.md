# Reusing the slot charges in the band prices

## Approach

Use the explicit table of InteriorTransportReuse2752 both for
checking donor selection and for reading the charges. If combining
the two checks, compare the selection and charges in one traversal
of the eight flags and retain the latter as a literal in the prices.

## Estimate

The tick difference is zero. Raw charge lists for the three replay
bands have 11352, 11114 and 11825 characters in Python decimal tuple
notation. A full literal for every band is expensive. First time a
slot checking just the selection, just the charges and their joint
value, using the same literal transport table in all three cases.

## Math for the proof

Fix K, P, I, v, with I.tables false = FN, and T = bandTables I v.
Write p(t) = perT K P I T v t. For Cert K P I v, the following
prices are exactly rates K P I.

    finishT K I T v (map (fun t => map Prod.snd (p t)) (range 44))

Indeed finishT_eq reduces finishT to finish and perT_eq reduces
each p(t) to per on v.take t. Apply rates_of_cert. This requires
no charge literals. The tariff's scale calculation only enters
the first projection of price. Reading the second projection still
requires the site vector, 93 fee terms for the sample tariff and
the final ceiling.

Alternatively, let C contain 44 charge lists. For every t < 36 check
the pair of the selected zmax and charges against (v[t], C[t]).
For 36 ≤ t < 44 check just the charges against C[t]. Then at
length 36 the first projections imply Cert. List extensionality
and the second projections identify C with the displayed charge
list. The two checks may be split over disjoint ranges of t.
No comparisons of digests or summed charges can replace equality
of individual entries.

## Lean cost plan

Use a generated single-slot timing probe with literal ordinary
tariff, transport and donor vectors. Compare the three results by
kernel reduction separately under synchronous profiling and avoid
expanding any unrelated band. In the connecting proof, switch to
the table equalities symbolically and rewrite under List.map.
