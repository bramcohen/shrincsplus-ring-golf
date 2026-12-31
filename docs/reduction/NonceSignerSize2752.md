# Declaration calibration after whitespace and comment removal

Use the 30 exact sources and timings of NonceSignerRates2752 at 1af205e34. Apply the lead minifier directly to these versions with the default comments, docs, trail, blank and indent passes. This avoids guessing a ratio for branch-only files. Source falls from 164012 to 150790 bytes. The measured times still belong to the original sources. No Lean run checks the transformed files here.

Count named theorem, lemma, def, instance, structure, inductive, abbrev and class commands with the section model's lexical convention. The 262 declarations include 183 proofs and 69 defs. For each class divide summed clipped seconds by total declarations D. Add 9.4 / (16 × median declarations per module) to that rate for the section model. Multiply by D and divide by total minified decimal KB to express this same model per KB.

| Sample | D | Median D/file | Min B | B/decl | Body s/decl | With launch s/decl | Body s/KB | With launch s/KB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| All 30 | 262 | 5 | 150790 | 575.53 | 0.23622 | 0.35372 | 0.41044 | 0.61460 |
| SignLog only | 192 | 5 | 116327 | 605.87 | 0.25760 | 0.37510 | 0.42518 | 0.61912 |
| Paths | 45 | 6 | 17603 | 391.18 | 0.00489 | 0.10281 | 0.01250 | 0.26281 |
| Numeric | 38 | 4 | 33517 | 882.03 | 0.36079 | 0.50766 | 0.40905 | 0.57557 |
| Sums | 105 | 15.5 | 41730 | 397.43 | 0.36943 | 0.40733 | 0.92955 | 1.02492 |
| Replay | 44 | 4.5 | 30120 | 684.55 | 0.03409 | 0.16465 | 0.04980 | 0.24052 |
| Assembly | 30 | 4 | 27820 | 927.33 | 0.25567 | 0.40254 | 0.27570 | 0.43409 |

Per-file inclusive body quartiles for the 30 are 0, 0.042 and 0.170 seconds per declaration. Corresponding size quartiles are 438, 711 and 1021 bytes. The pooled body rate exceeds the upper quartile because expensive files contribute many declarations. The 24 SignLog files give the closest domain match. Use class rates when work is identified and do not add launch allowances twice.

Copy only the 30 archived sources named in the I18 table from their recorded jobs to a fresh directory. Under isolated Python run minify.py (SHA256 2bf34e5ebaa19eed11206193847747573b8d4241601cea2081c4e07341f3cd75) with that directory, fresh output directory and --stats STATS. Run scripts/NonceSignerSize2752.py with the I18 sample, STATS, minified directory and fresh output file. STATS has SHA256 e941cbb82a4a82d62a5fc547624e9c847d6ef8ec3b02e74027e039eaef5fe20a. Sample output SHA256 879b178cda5ae34b07dbfbfa5e730d123f31934e0132925ea229c0f5af4886b7.

W22.I19 | I18 in declaration and minified byte units | stage 2 | astra-w22 | high | this note | 0 μG | 0 incremental B | 0 incremental CPU s.
