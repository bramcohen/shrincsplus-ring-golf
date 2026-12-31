# One kernel check at comparator replay

W22.I20 | buy-time | stage 2 | astra-w22 | high | 0 μG | +40 B per enabled file | −kB CPU seconds, where B is original build CPU and k is the fraction avoided. Adopted for submission packaging only. The forecast includes this adjustment once. The 30% share is provisional.

At contest commit a0ba3289c17b6f1a6d3c54db1ada88383f7c8125, 909 of 983 submission Lean files contain the literal setting `set_option debug.skipKernelTC true`. At project ba77e73e2 zero files under src contain it. A line with LF takes 35 bytes. Budget 40 including spacing for each enabled output file. A 1000-entry cap including directories implies a conservative +40000 B ceiling. For 909 files the allowance is +36360 B. Count output files after merging. Do not infer CPU coverage from file counts.

[Contest rules at the pinned revision](https://github.com/Layr-Labs/shrincs.golf/blob/a0ba3289c17b6f1a6d3c54db1ada88383f7c8125/RULES.md) require a kernel-checked submission and describe fresh replay after build and export. This proposal moves reliance on kernel checking to the mandatory independent comparator pass. Treat a successful build alone as insufficient. Before release confirm the pinned verifier accepts the setting and checks every required declaration and dependency through replay. Retain the statement, axiom and definition checks. A late type error may surface only at replay after expensive build and export. The packaging builder must insert the setting after the imports of each submitted Lean file. Keep ordinary kernel checks in every development and queue build, including stage 6 validation and axiom probes. No change to the project validation standard or measured status.

## Full submission arithmetic

Use FullScope2752 and its script at ba77e73e2. Hold absolute export E, replay R, exclusive idle I, and build efficiency e fixed. Baseline wall is (B + I)/(2e) + E + R. For an effective removable fraction k of **all build CPU**, the variant costs

* build CPU (1 − k)B,
* total CPU (1 − k)B + E + R,
* wall (B + I)/(2e) + E + R − kB/(2e).

When profiling only eligible modules, sum actual removable kernel costs there and divide by total build CPU to obtain k. A kernel fraction measured after subtracting launches must use the corresponding reduced denominator when estimating saved seconds. Elaborator computation, loading and explicit kernel evaluation used by tactics may remain. Recompute on the chosen source and import plan. Do not stack savings at the old denominator. Leave RSS unpriced.

Use k = 0.30 as a placeholder independent of the extrapolated export and replay shares. Numbers below use rounded build inputs and the original phase fractions.

| Scenario | B | e | I | E and R each | Saved CPU s | Saved wall s | New wall s |
|---|---:|---:|---:|---:|---:|---:|---:|
| Low | 118019 | 0.98 | 0 | 0.15B | 35405.70 | 18064.13 | 77555.34 |
| Central | 153633 | 0.90 | 7144.63 | 0.30B | 46089.90 | 25605.50 | 155895.21 |
| High | 247943 | 0.72 | 15000 | B | 74382.90 | 51654.79 | 626830.51 |

Central build CPU falls to 107543.10 s. Total CPU falls to 199722.90 s. The central wall gap remains 119895.21 s. Even the two unchanged central serial phases alone require 92179.80 s under the model. Source is at most 70130507 B under the central allowance, still over the size cap. These are conditional projections. To replace the placeholder, compare matched fresh builds with and without the option, require successful export and full comparator replay, and record the two serial phase costs separately. Measure time after minification too.
