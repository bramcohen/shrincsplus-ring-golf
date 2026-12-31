# W19.70 Generate the FinalP guard histogram literals

At cae8a714ff in Uniform2752FinalPGuardHistReplay, generate each
histBatchVal at elaboration time from histPairBlock lo n. Use
lo = 16i for 0 ≤ i ≤ 10 and n = min 16 (165−lo). Generate
histPairPack as the sum of those eleven literal results. Emit Nat
literals so later reads do not unfold the batch computations.
Retain every histBatch decision, histBatchSum_eq and histPair_eq.
This changes the supplied numerical answers only. Do not replace
the comparisons with an unchecked generation result.

For each ordered pair i,j multiply the two multiplicities. A zero
product gives zero. Otherwise put a contribution of weight times
the following coefficients at the indicated offsets.

| Offset | Index and coefficient |
|---|---|
| 48·index | g0 × 4, g1 × 4, g2 × 8 |
| 48·index + 24 | g3 × 48, g5 × 8, g6 × 8, g7 × 12, g8 × 4, g10 × 8, g2 × 8 |

Here g3 and g4 are identical, and g7 and g9 differ only by
commuting the two addends, so distributivity combines the two
pairs of contributions. The sum is an exact natural number identity
before extraction, irrespective of any carry. Induction on j gives
histPairRow, then induction on n gives histPairBlock. The contiguous
batches cover [0,165) exactly once, so the result of adding their
values is histPairBlock 0 165 by the existing split lemma. No
change is needed to the later digit bounds.

Run python3 -I -B docs/reduction/scripts/ReaderGuardHist2752.py.
Starting from the rectangle and multiplicity tables in
Alias29ContactsReplay, the pilot evaluates 14884 positive-weight
pairs and matches all twelve declarations byte for byte. Their
42711 B have SHA256
ee2bd81d3e34446294e182b577b4199479f56239c602086ebeb005b81088e2e1.
The existing inputs occupy separate regions and receive no credit.

From 42362 literal bytes reserve 12362 B for the generator, import
cost and overlap including SS19. Model −30000 B, +10 CPU s at about
0.67 ms per positive-weight pair, 0 μG. Reprice if the FinalP route
drops these checks or if SS19 explicitly counts their literals.
The source currently has a light import chain. Include any added
elaborator import in the combined build measurement, as well as
generation, kernel time, peak memory and printed axioms.
