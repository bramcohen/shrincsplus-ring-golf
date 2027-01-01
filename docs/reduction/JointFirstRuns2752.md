# First live arrivals and the shared rank law

[Reproducer](scripts/JointFirstRuns2752.py) uses exact integers and
fractions. This pilot starts from actual owner and turn prefixes and
the second rank book. It estimates the run law in isolation, before
any ordinary site prescriptions or near forcing. It cannot replace a
bound on the joint law with those prescriptions.

## Prefix count

Fix a target owner and its eight turns as the integer X in [0,256u).
The path site at date s+1 is the residue of X shifted right by 7-s.
A helper arrives at turn s precisely if its corresponding prefix differs
by an odd multiple of 2049. This gives the same child with opposite bit.
All possible odd multipliers lie from −7 to 7 since 256u ≤ 16384.
No such prefix comes from the target owner. Two arrivals on a single
helper are impossible here. After meeting, the integer difference of
the suffix words through a second meeting has magnitude below 256 and
must vanish modulo 2049, contradicting opposite last bits.

Let Hᵢ count eight-turn helper prefixes arriving on turn 4+i and
T=256(u−1). Turns 0 through 3 have no arrivals. Write Z=T−ΣHᵢ.
There are only 2, 3 and 4 different H vectors for u=16,32,64.
For a initial centers, c of them still centered at date 4, q−a other
labels and day multiplicities d of positive total m ≤ 14, the exact
probability times ∏ dᵢ! is

    (q−a) falling m · ∏ Hᵢ^dᵢ · Z^(q−a−m) / T^(q−a).

The falling factor counts assignments to distinct labels. A departed
initial center cannot reenter by date 8. The no-arrival class includes
all unassigned noncenters, independently. No condition on a previously
tested root hit is imposed.

For Pᵢ = ceil(32 basic(u,q,4+i)), compare this probability after the same
factorial cancellation with the distinguished-day majorant

    [Σ dᵢ (Pᵢ−32c)] · ∏_{l=1}^{m−1} (max P−32(c+l))₊ / [m (2·2048·32)^m].

Only positive Hᵢ are used in the sum. Taking c=a minimizes this majorant.
The test also drops all Z/T factors for unused labels, as the history
relaxation does. Equivalently, each live day satisfies
2·2048·32·q·Hᵢ/T ≤ Pᵢ and Pᵢ ≥ 32q. Subtracting 32(c+l)
therefore covers the falling factor at position l. Take the first
factor at a distinguished day and the maximum at later positions, then
average over the m choices. For m=0 the upper bound is one.

## Results

All 457,301 positive-count comparisons pass at q=4 through 28. Minimum
relative room before dropping Z/T, by width, is 0.184%, 0.429%, 0.480%.
After dropping it, u=16, q=15, a=c=0, H=(0,0,0,1), m=1 is **exactly
tight**. Both sides equal 15/3840. No uniform improvement follows.

For the rank part the script independently scans 65,025 weighted word
pairs and all 16 relative turn strings for each possible start date.
A slot is lost before entry or after divergence, won on divergence,
and lost during a continuing run precisely when the helper digit is
smaller. For each common target word this produces the five pairs of
exit/survival multiplicities for each forbidden win set. Their grouped
counts match EarlyWords.profiles(1) on all 14,400 coordinates. The
comparison keeps the common target across helpers. Later releases,
ordinary root matching and conditional choice of the first cone still
need a joint history argument.
