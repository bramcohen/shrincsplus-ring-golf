# Direct terminal rate refinement

## Numerical result

The smaller of two prices leaves more room. These are floating-point estimates of Direct only. None is an end-to-end certificate or a credit to the shared ledger.

| Variant | Price, μG | Saving from baseline, μG |
| --- | ---: | ---: |
| Grouped masks, two activation marks | 1084.374932 | 0 |
| Subtract spent exits at seven and eight | 1074.473908 | 9.901024 |
| Refine unselected owners only | 928.522173 | 155.852759 |
| Both together | 920.089083 | 164.285849 |

The second adjustment interacts with the first. After refining unselected owners, the spent exits save **8.433090 μG**, so adding the standalone gains would overstate the savings by 1.467934 μG. Uniform2754ChainRimWarm.csv breaks down all 26 loads.

From trade2755, with the usual generator dependencies installed, the joint replay is

```bash
python3 -B Uniform2754ChainRimInput.py /tmp/rim-fixed-input
c++ -std=c++20 -O3 Uniform2754ChainRimFull.cpp -o /tmp/rim-sim
for q in $(seq 3 28)
do
  RIM_GROUP=1 RIM_TWO_MARKS=1 RIM_LOOSE=1e5 RIM_WARM=4 RIM_OFFSET=1 \
    /tmp/rim-sim "$q" 25 1e4 /tmp/rim-fixed-input
done
```

Omit RIM_OFFSET for the unselected-only price. Omit RIM_WARM for the original unselected rate. Numerical experiments below 4 are unsupported.

## Why 4 works

The end sums originally charged every recent, unselected owner at 8/2048. WarmCore defines a stronger requirement for releases at word 7 or earlier with radius at most 2. They must have age at least nine. The full endpoint at time 44 satisfies that requirement without any further history. In Warm.narrow, before age nine the absolute separation is strictly less than 3 × 256, and the difference of two positions reached from the frontier adds less than 256. This rules out a separation of 1024. Warm.endAge and Warm.stampAge use the same extra delay for ordinary arrivals and stamps.

At age nine the density bound is 4/2048. At radius four without a mark the prepayment is four, which pays for leaving the age bound at eight. Marked radius four retains 8/2048, and so do releases in word eight. The end guard can use time 44 for an owner released at time 36, when only eight steps have elapsed. A uniform 4/2048 cap would therefore need a further argument.

WarmCore.basic and Warm.basicLaw prove both the ordinary counting and frontier conditions for the new single-owner fee. WarmBridge.discount proves it never exceeds the old fee.

## Recovering the exact counts

Under Well 7 and an available plain word-seven run, wellStep excludes marked radius four in the resulting word-eight entry state. Hence all unselected owners dark on the last word get at most 4/2048, or 1/2048 when already mature. Last-word participants that end inactive still get 8/2048. This reasoning is specific to the plain branch. Keep duty and all coarse fallbacks on the original pricing.

Temperature.cap and Temperature.grouped in Uniform2754ChainRimWarmLabels prove the fee inequality and exact physical list permutation. The number of hot labels is given by

```
hot = ctx.dark - (ctx.common + ctx.extra)
    = entering the last word or activated there - live after the last word.
```

Each selected common or extra label was dark on the last word. Therefore none can remove a hot label. At each term in the kernel, with P distinct selected common owners, s selected extras and k recent selected common owners, the final counts are

```
n = ctx.dark - (P+s)
recent = ctx.recent - k - s
low = n - recent
medium = recent - hot
```

The exact physical inequality hot ≤ recent holds even after selection. Clamping to min(hot,recent) in formal cells outside the feasible domain allows monotonicity in recent. These formulas use only existing context fields.

## Applying the change

Uniform2754ChainRimWarmPatch.py emits an isolated tree. It leaves the shared sources unchanged. It changes only the no-ticket branch of pairRate, adapts its local ordinary and signed proofs, and routes four other comparison lemmas through Warm.discount. To test just the two proofs after building WarmCore, Warm and WarmBridge locally, use

```bash
python3 -B Uniform2754ChainRimWarmPatch.py --test --only \
  Uniform2754OrdinaryHistoryDrawPrecise Uniform2754OrdinaryHistoryProbeSignedLast
```

The isolated tests are for interface compatibility. All nine edits passed individual checks with the isolated directory first on LEAN_PATH. These were DrawPrecise, ProbeSignedLast, the four comparisons in AgeRate, BucketRate, Cluster and TimedRate, the fee in Owners, the fallback comparisons in Vacant and the equality in WarmSelected. Run the same script with --test and no --only filter to repeat them, including the three helpers.

A release must rebuild the full dependency graph from source after applying the overlay. The isolated checks use existing compiled imports. In particular, the theorem named selected is only valid once the new definition of pairRate is in effect.

## Additional offset refinement

Uniform2754ChainRimOffset carries two extra temporary results per terminal transition, the number of age-three owners chosen and the number of marked owners among those chosen. The update subtracts both before calculating the dormant charge. It never subtracts age-four owners a second time. OffsetMatrix checks the two-word protocol, OffsetTerminal checks its physical upper bound, OffsetLibrary checks the menu transfer, and OffsetAction reuses the original prefix protocol. These files do not modify the original definitions.


## Lean integration status

The project file prefix is Uniform2754ChainRim. The following checks use the unchanged shared tree and the named Current hypothesis.

- WarmLabels, WarmLift and WarmPay cover label counts, weighted lists and exact fee comparisons. WarmKernel compares the updated cost with the older broad cost.
- WarmBoard, WarmIdle, WarmJoin, WarmCanonical and WarmPure turn selected and idle assignments into the two menu prices. WarmQuote handles the three disjoint size regions and both coefficient lanes.
- WarmLibrary proves Temperature.jointValid for every verified library. WarmSweep uses the existing two-mark rank catalogues and seven-word prefix. WarmTotal proves Adjusted.formula and Adjusted.invoice with MenuDP.actualRaw.expand and MenuDP.menuVerified.
- WarmCompact proves that the terminal live count saturates at six and that a fine entry is bounded by the old coarse price for every value of the four extra spent-exit counters. WarmRough proves Adjusted.coarseEnd, which also sums the last two words. It discharges Ready.baseAll once the one-dimensional coarse price table is dominated by W.wild 0.
- The symbolic invoice counts the common truncation allowance once. Its right side in μG is the direct table cost times a million, plus dutyPrice E, plus 0.123. It does not give a numeric direct table cost by itself.

### Remaining checks

1. Keep Current explicit until the shared sources are patched and all dependent sources rebuilt. Use Temperature.selected from the isolated patch after that rebuild.
2. Fix a positive integer rounding scale and evaluate the rank lanes using the certified catalogue. The row plan must supply nonnegative majorants for both marks together at all seven prefix stages. Verify wildNN, majorNN and safe.
3. For each width, load 3 through 28 and position d, choose retained rows independently. Verify the coarse two-word costs against W.wild 0 with coarseEnd, then the retained detailed pool against W.quoted 0. These are baseAll and baseKept.
4. Check rollAll and rollKept for all seven prefix stages. These refer to the same retained-state policy as the terminal row test. Their aggregate gives Adjusted.Checks.
5. Certify tableCost (planRate W) at the selected scale, supply the separately proved Due guide E, and combine with Adjusted.invoice. Only this numerical replay can replace the provisional estimate on the ledger.

### Grouped arithmetic path

Use WarmShared and Adjusted.sharedInvoice when sharing the large table entries. WarmMasks defines MenuDP.sharedRaw and proves MenuDP.sharedReady by taking coefficientwise maxima before the scale division. It uses the same cutoff of 13 owners, all long entries, and the short late entries with at least four extras. Early rows share by mask cardinality. Ordinary late slots and the two live-indexed late slots stay in separate classes. For the special slots, the key counts bits of the three-bit live bin and the last bit of the slot index. Values 6 through 9 of the formal live limit have separate keys because those values are absent after clipping for loads at least 13. A larger integer witness is permitted if it dominates these ceilings. These symbolic definitions do not assert a bitwise match with the floating-point generator.

The latest local checks of all 20 Warm-prefixed sources matched their logged SHA-256 values. Total CPU was 296.59 seconds including imports, with a maximum RSS of 7.514 GiB. The nine isolated changed or added files checked separately in 106.78 CPU seconds, with peak RSS of 7.367 GiB. The three helper files are included in the 20 and identical to those in the patch output. These timings exclude the clean dependency rebuild and all pending numerical certificates.
