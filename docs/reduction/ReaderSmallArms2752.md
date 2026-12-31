# W19.53 Six triangular matches with a retained border

In the redirected S projection the SmallReplay and ChainBinsPlane
modules import SmallBuilt for the corresponding index. Retain those
redirects. Generate the definitions and replay declarations only.
For each s in order use the following (u,b,L,t).

    (16,0,9,8)  (16,1,8,9)  (32,1,8,9)
    (64,1,8,9)  (16,2,10,12) (16,8,9,12)

Generate literal match arms in lexicographic order for x,y < L with

    max x y = L−1  or  x+y ≤ t.

Each right side is eval% packedPlane u b L x y with the five literal
arguments. Append the wildcard returning zero. In particular the
outer row and column must survive the triangular cutoff. For example
at s = 0 the pair (8,8) is present despite 16 > 8. Outside the border
the omitted pairs correspond under i=L−2−x and j=L−2−y to i+j < d,
where d=2(L−2)−t. Since 0 ≤ d ≤ L−1, each such nonnegative pair is
admissible and the omitted count is d(d+1)/2. This leaves 60, 58, 58,
58, 90 and 78 arms respectively. The claim is exact reconstruction
of the existing match including defaults. It needs no assumption
that an uncomputed packedPlane is zero.

Generate the nine row proofs in each replay module by the original
decide +kernel on replay s L data k = true for literal k from zero
through eight. The passed statement follows by interval_cases on
k ≤ 8 and the matching row proof. Keep all axiom prints. The
generated checks still consume the actual data and Series.low.
This change does not combine the expensive decisions into one.

Run python3 -I -B docs/reduction/scripts/ReaderSmallArms2752.py.
At 315d20a4c the declaration regions match byte for byte with
combined SHA256 638ebd965f1860cd1c7d1cd92eda6810f628dfca259bbef934de82a54be72283.
The definitions take 16842 B and the replay proofs 4720 B. Reserve
10562 B for shared command code, invocations, name and spacing
overlap. Model −11000 B, +5 CPU s at about 10 ms per arm or proof,
0 μG. Exclude headers, SmallV, and ChainBinsPlane proofs. Reprice
if replay changes and measure actual combined bytes, CPU, peak
memory and printed axioms before adoption.
