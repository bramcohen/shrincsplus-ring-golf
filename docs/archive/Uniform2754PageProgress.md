## Page proof progress

Load 1 passed via First.paid_all. For every subsequent load, each of the first five blocks needs three widths. Each of the last six needs just one. The reuse theorem supplies the others. Each of these 21 pages must pass both the price and successor support tests.

| Load | Price pages | Peak GiB for join | CPU seconds for join |
|---|---:|---:|---:|
| 2 | 21/21 | 6.87 | 13.7 |
| 3 | 21/21 | 8.69 | 18.9 |
| 4 | 21/21 | 10.50 | 39.9 |
| 5 | 21/21 | 7.20 | 54.1 |
| 6 | 21/21 | 7.97 | 108.3 |
| 7 | 21/21 | 9.64 | 206.3 |
| 8 | 21/21 | 8.82 | 368.6 |
| 9 | 21/21 | 6.42 | 10.2 |
| 10 | 21/21 | 6.42 | 15.5 |
| 11 | 21/21 | 6.42 | 14.2 |
| 12 | 21/21 | 6.42 | 15.0 |
| 13 | 21/21 | 6.42 | 13.1 |
| 14 | 21/21 | 6.42 | 11.5 |
| 15 | 21/21 | 6.42 | 12.5 |
| 16 | 21/21 | 6.42 | 8.7 |
| 17 | 21/21 | 6.42 | 11.2 |
| 18 | 21/21 | 6.42 | 10.7 |
| 19 | 21/21 | 6.42 | 17.2 |
| 20 | 21/21 | 6.42 | 17.2 |
| 21 | 21/21 | 6.42 | 13.1 |
| 22 | 21/21 | 6.42 | 13.4 |
| 23 | 21/21 | 6.42 | 12.3 |
| 24 | 21/21 | 6.42 | 11.5 |
| 25 | 21/21 | 6.41 | 11.0 |
| 26 | 21/21 | 6.42 | 12.9 |
| 27 | 21/21 | 6.42 | 11.3 |
| 28 | 21/21 | 6.42 | 13.0 |
| **Total** | **567/567** | | |

0 price pages remain. 567 are in complete loads and 0 passed individually.

All price loads joined.

The table counts price proofs only. [Support passed on all 567 pages](../../src/Uniform2754ChainSupportAll.lean). [The combined proof](../../src/Uniform2754SmallPanelActive.lean) includes loads 1–8 and 28. Times include startup for the join and exclude imported modules. A fresh build and final comparison remain separate checks.
