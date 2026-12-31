# Testing the untimed model on the archive extension

Use the 305 additional exact observations of NonceArchive2752 at 04cc3692e only after reproducing the frozen 96-tree prediction of Untimed2752. Keep the same clipping convention. The result reproduces the original 4205.56 measured plus 17643.54 predicted CPU seconds.

| Group | New observations | Actual body s | Predicted s | Predicted minus actual s | MAE s | RMS error s |
|---|---:|---:|---:|---:|---:|---:|
| Added | 14 | 1.94 | 8.68 | 6.74 | 0.4814 | 0.5653 |
| Signer | 164 | 302.21 | 460.63 | 158.42 | 2.3283 | 3.9106 |
| R | 15 | 2.04 | 15.48 | 13.44 | 0.8958 | 1.3648 |
| Fixed | 112 | 56.30 | 194.76 | 138.46 | 1.4451 | 2.0003 |
| All | 305 | 362.49 | 679.55 | 317.06 | 1.8488 | 3.1303 |

The user component contributes 330.48 of the observed 362.49 seconds. Underprediction on the prior 710 has reversed on this sample. These jobs do not form a random sample of the remaining work. In particular, do not apply the observed ratio to the 7923 remaining predictions.

Replace just the matched rows in the frozen fit. This yields 4568.05 observed plus 16964.00 predicted, or **21532.05 residual CPU seconds**. As a separate sensitivity, refitting 96 trees in original, prior update, then alphabetic archive order gives totals of 20346.15, 19908.78 and 20946.60 seconds for seeds 110, 111 and 112. The range over three seeds does not quantify sampling uncertainty. Retain the direct replacement for accounting. Leave launch costs and all other terms unchanged.

Run scripts/NonceArchiveFit2752.py from the repository under isolated Python with TABLE BLOBS TREE as in Untimed2752, then ADD from NonceArchive2752. The script checks the reference code digest and the incremental observations before execution.

W22.I17 | Replace frozen fitted predictions on the 305 | stage 2 | astra-w22 | high | this note | 0 μG | 0 B | −317.06 CPU s versus Untimed2752, alternative baseline to W22.I16. Count once.
