# W19.63 Generate the Wave capacities and allowances from q alone

At 315d20a4c the 46 pairs of words in Alias29WaveNumbers and
Alias29WaveGaps can be computed without a literal table. Generate
ordinary literals and retain all valid and Forecast proofs and prints.
The following rules reproduce the exact witnesses.

## Capacity recurrence

For 28 ≤ q ≤ 73 put m₀ = q and h₀ = 0. For n = 1 through 45 use
h = 1 through min(11,max(1,n−1)). In particular the step back to
zero is used only at n = 1. This restriction reproduces the source.
It is stronger than the verification predicate. For example q = 28,
n = 8 also permits h = 8 with m = 250, whereas the source chooses
h = 1 and m = 252.

Fix h and c = m at n−h. Write w = m+1. For w ≥ 2^h the verification
inequality reduces to c+qh < w, since work w h = h·2^h. For
2^j ≤ w < 2^(j+1) with 0 ≤ j < h, unrolling work yields

    work w h = j·2^h + (2^(h−j)−1)·w.

Indeed the first j terms each contribute 2^h after all subsequent
doublings, and the rest sum a geometric progression times w.
The required inequality becomes

    (2^h − c − q·(2^(h−j)−1))·w > q·j·2^h.

Discard nonpositive slopes. Otherwise the first possible w is the
maximum of 2^j and one plus the integer quotient of the right side
by the slope. Keep it only below 2^(j+1). Minimize w−1 over these
candidates and c+qh. The latter is always feasible because both
minima in the original cost are bounded by their power-of-two
arguments, even if c+qh+1 < 2^h. In that case its interval was
already examined. Minimize the resulting pair (m,h) lexicographically
over the prescribed jumps. Pack m + 4096h in field n of width 16.
The pilot checks every m below 4096 and the direct work recurrence.

## Allowances

For n = 1 through 34 compute

    Vⱼ = floor((m at n−j + (2^j−1)q) / 2^j)

for 0 ≤ j ≤ min(n,11). Keep candidates with 2^j(Vⱼ+1) ≤ 2048.
Pack the minimum in field n−1 of width 11.

To see the rule, expand window at width w between 1 and 2048.
Depth j is reached precisely when j ≤ n and 2^j w ≤ 2048,
because each preceding recursion tests its width against 1024.
The map x ↦ floor((q+x)/2) preserves minima and its j-fold iterate
at x is floor((x+(2^j−1)q)/2^j), by division with remainder.
At depth j the width cutoff 2^j w thus contributes at least w at
the root, while the capacity contributes Vⱼ. Hence window < w
exactly when a reachable Vⱼ is below w. For that candidate the
least such w is Vⱼ+1, and it is reachable precisely under the
displayed test. The pilot checks existence and the original recursive
window inequality for all 1564 fields.

## Accounting

Run python3 -I -B docs/reduction/scripts/ReaderWaveForms2752.py.
Both declaration regions match byte for byte including the original
proof bodies. The 13606-byte cap region has SHA256
ca8e034a09cc2a914ffe703d59478acb9656aaffa0db4dc352b9a40956c66c08
and the 9833-byte gap region has SHA256
32051c1a3e990ff6a70b27751827c127acb3f270f6542f0229068cf2ef5f262e.
Use a shared command with separate modes for the two modules.
Reserve 10439 B for generation, invocations, spacing and names.
Model −13000 B, +5 CPU s allowing about 54 ms per word, 0 μG.
Measure combined bytes, generation, peak memory, kernel checks and
printed axioms before adoption. No change to the capacity predicates
or the globalCap or shorten proofs is needed.
