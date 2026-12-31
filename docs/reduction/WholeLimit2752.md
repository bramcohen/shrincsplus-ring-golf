# A necessary memory allowance for every ordinary partition

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WPL | 2 high | astra-w20 | WholeLimit2752.py | 0 | 0 | 0 credit |

For the 12075-member WPS inventory only. See [WholePrune2752](WholePrune2752.md) for the smaller dispatch.

Under the corrected additive rule even the flat C56 case
needs 701 to 709 launches and leaves at most 75.684796 worker
seconds for replay and other idle time. At 39971960 B extra
per process this interval is empty. This applies to every
partition satisfying the WholeBundles ordinary slot rule.
Changing the rule or splitting a long proof changes the problem.

## Clipped volume

Use WholePressure2752 inputs and call WholeLimit2752.py with
the same arguments. For each of 12075 names let c be the maximum
observed excess above 7 GiB, floored at zero, plus 32 MiB plus
12288 times WPP378 projected member bytes. Use both observation
sets. Let L be 3 GiB minus the per-process allowance h, with
0 ≤ h < 3 GiB. Each bundle either has total charge at most L
or consists of one oversize name. The sum of min(c,L) in
either case is at most L. Summing over the partition proves

    V(L) = sum min(c,L) ≤ launches × L.

This does not require any ordering hypothesis. V(L)/L is
nondecreasing with h by the termwise formula min(c/L,1).
At zero pad V is 2257227534336 B, requiring 701 launches.
The 43 oversized members stay the same through h = 39971960,
so V falls by 43 per byte while 709 L falls by 709. At
39971959 B the difference V − 709 L is −618 B, at 39971960
it is +48 B. Thus every greater allowance also needs at least
710. With h = 64 MiB the bound is 715.

## Independent time bound

ScalarCellsA, B, D and TopAllowanceCheck have c above 6 GiB.
Each is a singleton that cannot coexist with any other process
under 20 GiB active. In flat C56 their bodies take 1348.24,
1448.12, 1799.90 and 60.06 s. Include four launches and hence
at least 4693.92 s idle on two workers. All bodies together
cost 36429.88 + 24211.115204 s. This includes the unplaced
charges without requiring any particular location for them.
Each extra job still pays the base and each launch costs 9.40 s.

    2 wall ≥ 60640.995204 + 9.40 launches + 4693.92.

At 709 this is 71999.515204, at 710 it is 72008.915204.
Even at 701 adding the C60 premium of 1103.107256 precludes
ten hours. The higher TR14 case already fails on forced idle
and body time. These are conditional model implications.
Unconditional memory claims require measurements on the rewrite.

## Exact arithmetic interface

Use bytes and microseconds. The two inequalities above supply
the hypotheses of the following Lean statement.

~~~lean
theorem slot_exclusion (L V launches wall : Nat)
    (volume : V ≤ launches * L)
    (gap : 709 * L < V)
    (cost : 60640995204 + 9400000 * launches + 4693920000 ≤ 2 * wall) :
    36000000000 < wall
~~~

If launches ≤ 709, multiply on the right by L and compose
with volume to contradict gap. Hence launches ≥ 710 and the
cost inequality gives the strict result by linear arithmetic.
This note supplies the argument only.
