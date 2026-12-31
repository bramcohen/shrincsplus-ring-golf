# Section 7 reference measurements

Use six measured files per class. Twenty-four are signer files. Four Late files supply numeric checks and two Rim files supply comparable finite sums. The sample is purposive and small. It does not measure a new integrated signer. The 30 rows contain 164012 raw source bytes, 183 theorem or lemma declarations and 69 def declarations. Abbreviations, structures and inductives are counted separately. Every row matches its archived source, target SHA256 and build-state manifest, with one successful timed process and an object. The selection uses the lowest total CPU among eligible exact records as in NonceArchive2752. That convention can understate costs.

## Pooled rates

Divide total process CPU or total clipped CPU by the class total of proofs or decimal KB. Clip each process separately as max(user − 3, 0) + max(system − 6.4, 0). The clipped columns apply to a model budgeting launches elsewhere. Raw CPU includes one process launch per sampled module. Use a single denominator. The byte and proof rates estimate the same work.

| Class | B | Proofs | Defs | Raw s/proof | Raw s/KB | Clipped s/proof | Clipped s/KB | Max RSS GiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Paths | 20345 | 27 | 16 | 1.5830 | 2.1008 | 0.0081 | 0.0108 | 6.250 |
| Numeric | 35658 | 33 | 5 | 2.0715 | 1.9171 | 0.4155 | 0.3845 | 8.057 |
| Sums | 45774 | 64 | 33 | 1.4573 | 2.0376 | 0.6061 | 0.8474 | 7.034 |
| Replay | 32825 | 37 | 7 | 1.4716 | 1.6588 | 0.0405 | 0.0457 | 6.263 |
| Assembly | 29410 | 22 | 8 | 2.7709 | 2.0728 | 0.3486 | 0.2608 | 6.334 |
| All | 164012 | 183 | 69 | 1.7474 | 1.9497 | 0.3382 | 0.3774 | 8.057 |

## Per-file spread and use

Each triple is the inclusive lower quartile, median and upper quartile across individual file rates in seconds. These are descriptive spreads. Use the actual missing declarations as units, since parent rows can include their children.

| Class | Clipped per proof | Clipped per KB | Closest work |
|---|---|---|---|
| Paths | 0 / 0 / 0.018 | 0 / 0 / 0.028 | 7.7.3 path and reserve witnesses, 7.8.3 trace endpoints |
| Numeric | 0.214 / 0.358 / 0.458 | 0.151 / 0.196 / 0.320 | 7.8.4 explicit sheet entries, rounding and finite checks |
| Sums | 0.105 / 0.130 / 0.173 | 0.104 / 0.107 / 0.245 | 7.8.5–7.8.7 finite summation, joint prices and averaging |
| Replay | 0.003 / 0.037 / 0.073 | 0.007 / 0.030 / 0.038 | 7.8.3 and 7.8.6 deterministic case transport, fee and prefix accounting |
| Assembly | 0.012 / 0.062 / 0.506 | 0.012 / 0.056 / 0.224 | 7.9.2 and remaining 7.1 field conversions and final applications |
| All | 0 / 0.075 / 0.188 | 0 / 0.051 / 0.156 | Mixed scope only |

Use separate allowances for new conditional probability arguments, large kernel computations and 7.10 release measurements. None is validated by routine assembly. In particular, SignLogHT3WalkBudget2752 contributes 34.59 of 38.79 clipped seconds for sums. Omitting it gives 4.20 / 39 = 0.108 s per proof. Keep both sensitivities. SignLogCapChildReserve2752 has a light import closure and raw CPU below one second. Clipping zeros do not establish free proofs. Do not add these already measured files to the existing inventory.

Run scripts/NonceSignerRates2752.py under isolated Python from the repository with queue builds directory, REPORT from NonceArchive2752 at 04cc3692e, and a fresh output path. The output includes exact bytes, declaration counts, user and system centiseconds, RSS bytes, clipped centiseconds, job and SHA256. Its SHA256 is 860a2a943cc221d348ff794dfcb29ad191b847958120fc4cc40a6fc0d07844d0. The printed table converts process times to seconds. Byte rates here use original sources before minification.

W22.I18 | Section 7 calibration only | stage 2 | astra-w22 | high | this note | 0 μG | 0 incremental B | 0 incremental CPU s.
