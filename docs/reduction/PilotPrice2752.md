# Matching the ten pilots to the replacement forecast

Use ForecastSplit2752 at f7cc838a2 and the same pack41 members TSV.
Run `python3 -I -B docs/reduction/scripts/PilotPrice2752.py MEMBERS.tsv`.
The script pins each full SHA. Branch suffixes below follow
`bramcohen/astra-w23-`. Raw source sizes include shared readers.
Validation is pending for the trial modules.

| Rank | Branch | Lean commit | Old B | New B | Cut B | Evidence |
|---:|---|---|---:|---:|---:|---|
| 1 | topten | 1b3b8295c | 93869 | 92543 | 1326 | neither |
| 2 | pair-marker | 9ed3cfe3b | 21737 | 20065 | 1672 | B |
| 3 | quote-list | a8bf50357 | 111055 | 42446 | 68609 | B |
| 4 | quota-tel | d2e3ecdbb | 169344 | 167414 | 1930 | int3 |
| 5 | height-run | c3d7b5f8f | 88878 | 63501 | 25377 | B |
| 6 | line-pack | 0bbd4a96e | 83934 | 71109 | 12825 | B |
| 7 | cohorts | f8d672e16 | 11156 | 9354 | 1802 | int3 |
| 8 | Chain | | | | 0 | allocation only |
| 9 | parent-prod | 1e697f64d | 27355 | 26375 | 980 | neither |
| 10 | micro-frame | e003f9b54 | 56358 | 55848 | 510 | int3 |
| extra | shortcopy | fe02e3c46 | 85288 | 81236 | 4052 | B |

B means every old file matches the SHA256 and size of a purchase in
the written replacement column. The new files still differ from the
int3 inventory. For int3 the old files match the integrated inventory
exactly, but no direct B purchase is present. Neither means there is
no exact match in either source set. No savings are applied to C.

The nine Lean pilots change 63 distinct files and save 115031 raw
bytes across their separate branches. Four pilots replace 58 files
priced in B, saving 108483. Rank 2 uses the charged marker variant
at cca222e11. The main variant at 43d70d227 is an alternative only.
Rank 3 includes the date-block change from dd3892580 and counts it
once. The later decimal correction a72f311e5 changes prose only.
Rank 5 combines Interior and LargeFirst and pays the reader once.
Rank 8's 384 KiB is a planning allocation in FoldPlan2752 at d36296ba6.
It identifies no existing stream for the proposed dictionary.

| Conditional forecast | A | B | C | Total | Excess over 2^25 |
|---|---:|---:|---:|---:|---:|
| f7cc838a2 | 0 | 1920786 | 32361423 | 34282209 | 727777 |
| Four matched pilots | 0 | 1812303 | 32361423 | 34173726 | 619294 |
| Also seven disjoint ShortCopy files | 0 | 1808251 | 32361423 | 34169674 | 615242 |

The separate int3 opportunity is 4242 raw bytes across three files.
No pilot is installed in the measured 408765287-byte inventory by
this analysis. A remains the conservative whole-file lower bound of
ForecastSplit2752. Compatibility of the replacement graph, packaging
and its outstanding mathematical obligations remain to be checked.
