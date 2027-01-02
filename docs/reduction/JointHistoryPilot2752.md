# Local row comparison on three bands

[Reproducer](scripts/JointHistoryPilot2752.py) runs from the repository
root with python3 -I -B. Only final slack reporting uses floating point.

| width | q | triple | j | previous, high | operators | grouped keys | zero tests | merged keys |
|---|---|---|---|---|---:|---:|---:|---:|
|64|4|yes|27|0,4|99|2385|119|0|
|64|8|no|27|0,8|163|4124|166|810|
|64|12|no|7|4,12|131|6293|333|1084|

All 38,406 component and total inequalities pass on 12,802 keys.
The last band has 3,277 unmarked keys. In 78 keys its maximum left
plus maximum right strictly exceeds the maximum of the sums. Taking
a single largest total in those keys would understate the requirement.

## Interpretation

These are estimates **after** the label and arrival-law bounds of
[InteriorHistory](InteriorHistory2752.md). For each flag and operator
take c entering labels, m extra arrivals, and e in {0,1} compulsory
arrivals. Keep c+m+e ≤ q by distinctness within a block. The script
uses full shared-target profile counts from EarlyBlocks.coefficients,
then Möbius inversion over all 16 masks. With n possible rank words
and d distinguished arrivals (0 or 1), divide a field by

    n (16n)^(c+m+e) (2B)^(m+e-d) (m+e-d)!.

Multiply by InteriorWords.weights / DEN, including the distinguished
ordinary arrival factor when e=0 and m>0. Apply the exact mask charge,
clearing a free bit only in the charge. Keep the original mask for
the side split. Group by folded entrance, destination and mark, scaling
each contribution by 16^(max(h-l,0)−max(c-k,0)) at thresholds k,l.
For each c sum destinations in that group first.

For budget (A,B,T) the tests are max L ≤ A+T, max R ≤ B+T and
max L + max R ≤ A+B+T. Also checked the stronger three inequalities
with sums over c in place of maxima. Budget comes from InteriorFold.matrix.
Minimum positive-denominator relative slack among the maximum tests is
2.62849·10⁻⁹⁸ on core-only entries, 5.41636·10⁻¹⁶ on mixed entries and
0.357205 on folded entrance tails. Zero denominators all have zero demand.
At q=4, block 7, flag 0, forced day 0, c=3,h=0,marked, the left test
attains the core minimum. This is effectively equality. The 5.46% final
band margin cannot be spent independently on each local comparison.

## Consequence for proof design

Use exact rational mask probabilities throughout. On the core, upward
rounding is monotone separately on each nonnegative mask field, including
the nonquiet sum written without subtraction. On the tail, charge the
sum of both disjoint sides once, then add the scaled contributions over
entering counts. Each actual count is bounded componentwise by that sum.
The pilot supports this comparison, conditional on the common profile
law, arrival prices, and slot charges. It does not establish that actual
ticket histories inject into these profiles or that the first-date sieve
pays their price. Those remain the main proof risks.
