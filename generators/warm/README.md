# Warm endpoint menus

From the repository root, run

```sh
python3 -B generators/Uniform2754WarmMenus.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/SHA256SUMS)
```

Use the four outputs as Lean sources when building the warm loads. Keep
them outside Git. The module templates contain the proof interfaces. The
only numerical input file is `src/Uniform2754OrdinaryGapLimits.lean`.

Load 5 uses a 160-bit replay, with one extra part in 65536 for rounding.
The tight rear menu leaves the fresh-ticket factor outside its coefficient.
Loads 8 and 9 use rounded integer steps and pack each upper bound in a
40-bit slot with a 28-bit mantissa and the exponent starting at bit 29.
The mask prices convolve the decoded bounds before a second upward rounding.
The generator proposes witnesses. Lean checks the menu and price inequalities.
