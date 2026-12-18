# One mixed state with automatic successor lookup

The [mixed pilot](Uniform2754ChainCompactMixPilot.lean) uses the unblended S8 H48 W12 archive, load 8, block 5 and counts (k,x,y,h,w) = (2,0,0,1,1). This means four free companions, one older and one fresh. All 66 lanes pass the exact comparison. The largest ratio found independently by the integer evaluator is 0.999907534 at lane zero. Lower ratios are better. This margin belongs to one stored price, not to the aggregate ledger.

## Evidence and limits

- [Route](../src/Uniform2754ChainCompactMixRoute.lean) computes the dense rank of all five counts. It proves the index is in bounds for every valid tuple, the successor population identity and the scaled effect of a spill with d = 111/100. A synthetic W singleton looks up the special coefficients but uses the physical t = 1 and l = 0. Consequently next W remains 1. The H singleton uses t and l = 1 and therefore leaves next W at 0.
- [Quote](../src/Uniform2754ChainCompactMixQuote.lean) proves the four-profile maximum bound and expands the grouped formula. For each H count l = 0,1 the coefficients across t = 0 through 5 start as 1,6,14,16,9,2. At l = 0, t = 1, the ordinary coefficient falls to 4 and one synthetic W term is added. No assumption about the sign of the W correction is needed.
- [State](../src/Uniform2754ChainCompactMixState.lean) performs the exact comparison after clearing the integer denominators. All arrivals up to t+l = 4 use the 348 detailed outcomes, including four separate price sums for each H singleton. Three larger cells use 114 spill contributions with the supplied tail T[6]. They are (t,l) = (4,1), (5,0) and (5,1). Each uses the physical mass, tail at the outgoing follower count, multiplier 4^l and d to the power 2(a+b)+1−l. These cells fit the local P input of Small.quote. Z is zero because k+t+l never exceeds eight. Higher-load overflow beyond that cap still needs Z.
- [Bridge](../src/Uniform2754ChainCompactMixBridge.lean) defines the offers used in Group.total. [Data](Uniform2754ChainCompactMixData.lean) supplies raw outcomes, two full 1,287-entry tag blocks, local prototype pages and the nine tail prices. No entry-by-entry successor tag appears in the raw rows. [Test](Uniform2754ChainCompactMixTest.lean) proves the Small.quote bound. Pilot.ready checks that the source and every detailed successor are present, that the coefficients fit the carry-free representation and that all spill exponents fit the common denominator. Pilot.grouped is unconditional for these numerical offers. Pilot.physical assumes Cover, a symmetric continuation and nonnegativity.
- The remaining logical inputs are certification of the physical rows and tail prices and consistency of the data with adjacent blocks. The numerical T[6] vector was rounded upward after adding a 2⁻³⁰ relative reserve to the floating calculation. No claim is made that this alone establishes the scalar envelope. The proof is for the supplied inputs. No final credit follows from this local check.

## Scaling and reuse

[Units](../src/Uniform2754ChainCompactMixUnits.lean) clears the arithmetic scaling. The ordinary and synthetic integer row sums use the divisor 2048·1445·(16·1445)²·(32768·1445)^m·2²⁴⁴ where m = t+l. For the H singleton the maximum is formed at four times the price, then divided by four. The four inputs p1,p2,p5,p6 give the numerators 8p1−p5−p6, 8p2−p6, 4p5+2p6 and 4p6. The spike_bound lemma upper-bounds the original maximum from the four linear identities. The rational expression for every spill is given by spill_price using Small.factor on the actual outgoing counts.

The automatic successor rank, integer row checker, spill exponent, H maximum and W correction are separable. The polynomial in Mix.bill is specialized to four free, one W and one H. Other states need different coefficients, and rates other than one require their own normalization. Do not extrapolate this example to a full verification time. The data file intentionally includes both full tag pages, so use shared modules rather than emitting one copy per test.

## Reproduction

Follow [the compact arithmetic instructions](Uniform2754ChainCompact.md) through generation of the archive and the Cell and Fields modules. Also build Uniform2754SmallQuote and Uniform2754SmallPotential with their dependencies. Then run from this directory.

```sh
python3 -B Uniform2754ChainCompactMixPilot.py "$tmp/raw" "$tmp/archive"
for module in Route Quote State Data Test Bridge Pilot Units
do
  LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh "Uniform2754ChainCompactMix$module"
done
```

The [measurements](Uniform2754ChainCompactMixMetrics.jsonl) are local module runs with wait4 peak RSS. The exact numerical comparison used 9.97 CPU seconds including imports and peaked at 6.27 GiB. The input file occupied 332,008 bytes.
