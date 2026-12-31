# Front alternatives on the combined trial

Use docs/reduction/scripts/SelectorPrice2752.py for the source comparison.
The 108 path names match ProductionTrial2752 at each stage. This reuses
its 1238815 B prior charge in the conditional 35357969 B route.

| Commit | Bins B | Minimal and aggregate B | All 108 B | Projected B | Over 32 MiB |
|---|---:|---:|---:|---:|---:|
| 228a314de | 126074 | 28327 | 289151 | 34408305 | 853873 |
| 7e3285ac7 | 52327 | 28327 | 215404 | 34334558 | 780126 |
| bc980c847 | 16530 | 28327 | 179607 | 34298761 | 744329 |
| d94caa134 | 16530 | 11775 | 163055 | 34282209 | 727777 |

The unchanged 57 paths include the codec, still needed by other
clients. Each row replaces the preceding row. The last row saves
126096 B against production and 1075760 B against the prior charge.
The separate 1387 B CacheHits2752 audit is outside these figures.

SortedBins2752 changes column order but keeps all 340 bin proofs.
NineBins2752 keeps the 34 rows_good statements with 306 premises
discharged inside their proofs. ThreeColumns2752 also removes the
210 table entry names, preserving all 14 tab_ok proofs. For the
original column order choose the first row. If only the original
named intermediate results are required the second row also keeps
them. The two reduced interfaces require a client review if reused
outside the measured inventory. No timing or kernel acceptance
claim follows from these prices.
