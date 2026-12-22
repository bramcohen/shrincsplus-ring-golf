# Rebuilding the small panel

From the repository root, set `OUT` to an absolute directory outside the
checkout. Install Python 3 with NumPy, a C++17 compiler and GMP with its C++
bindings. On Homebrew run

```sh
timeout 2400 python3 -B generators/panel/generate.py "$OUT" --gmp "$(brew --prefix gmp)"
manifest="$PWD/data/Uniform2754SmallPanel.sha256"
(cd "$OUT" && shasum -a 256 -c "$manifest")
```

Omit `--gmp` if the headers and libraries are on the compiler search path.
Set `CXX` to select the compiler. The reference run used Apple Clang 21,
GMP 6.3.0, Python 3.15 and NumPy 2.5.4 on arm64 macOS. The endpoint search
uses native binary64 arithmetic. A different compiler or CPU can change
the proposals. The driver checks all hashes before copying any files.

The driver uses temporary storage for the profiles, integer rows, scalar
bank, tag and prototype archives and the guard generator's auxiliary probe.
The following inputs are already in the repository.

* `src/Alias29Alphabet.lean` determines the threshold profiles.
* `data/pack_join_moments.csv` supplies the scalar guard moments.
* `src/Alias29Pooled.lean` supplies the three load banks.
* `data/pack_rank_terminal.bin`,
  `data/Uniform2754HighSourceRollingBounds78_2_8.csv` and
  `data/Uniform2754HighSourceRollingBounds78_3_8.csv` supply the rolling
  ledgers. Each tuned ledger uses the exact degree-zero and degree-one
  values from `Uniform2754RimArithmeticEnd.py`.

| Generated modules after the Uniform2754 prefix | Count | Construction |
| --- | ---: | --- |
| SmallPlane0–5 | 6 | Signed threshold profiles in lexicographic order |
| SmallBase, SmallQ1–28 | 29 | Low histograms and integer scalar recurrence |
| ChainCompactRows0–5 | 6 | Column-width packing of the GMP transition rows |
| ChainCompactStoreRoot, ChainCompactStore1–10 | 11 | Dense ranks, tags and shared prototypes |
| ChainDetailedMean, ChainDetailedData | 2 | Capped root prices at lanes 0 and 16 |
| ChainGuardSeeds | 1 | Existing guard generator with the scalar recurrence |
| HighSourceRollingArchive, HighSourceRollingBook, HighSourceRollingSparseBook | 3 | Dyadic terminal values and positive coefficients |

Add the output directory to the generated module search path for
`Uniform2754SmallPanelComplete` and `Uniform2754ChainPhysicalInvoiceFit`.
The hashes establish reproducibility. Lean checks the actual receipts.
These 58 sources add 16,057,816 bytes (15.314 MiB) before any compaction.
The 32 MiB gate applies to the entire submission.
