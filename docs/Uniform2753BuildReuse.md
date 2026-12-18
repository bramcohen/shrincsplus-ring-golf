# Verification reuse, 16 December

Dan's B1 planner at 5b1a7035 already counts each reachable module once. I used an empty cache, a 22 GiB combined limit, and the live source directory as an overlay for five targets. This is an overlapping sample of work in progress. It does not represent the final archive.

| Measurement | Result |
|---|---:|
| Independent builds of five targets | 37,328 module visits, 316.90 worker-hours |
| One combined build | 9,479 distinct modules, 89.57 worker-hours |
| Estimated work avoided by sharing imports | 71.74% |
| Two-worker simulation | 44.79 elapsed hours |
| Single-thread, source-matched records | 8,730 modules, 50.17 CPU-hours, 80.99 summed elapsed hours |

The last line uses the median successful wait4 measurement for each source digest on this machine. It excludes unmatched modules and includes time spent loading dependencies into separate Lean processes. Concurrent workloads affect elapsed time. The CPU total is useful for ranking optimizations. It cannot certify a contest runtime. In particular, do not subtract the import savings again from the two-worker forecast.

## Reproduce

Use the B1 version of Uniform2754Build.py in the private checkout and point LIVE at the active trade2755 directory.

```sh
python3 -B Uniform2754Build.py --plan --budget-gib 22 --out "$EMPTY" --overlay "$LIVE" --json "$PLAN" Uniform2753Sides Uniform2753SharedLimit Uniform2753ServiceRows Uniform2753InstalledGame Uniform2753WireFlight
cd "$LIVE"
python3 -B Uniform2753BuildOverlap.py "$PLAN"
python3 -B Uniform2753BuildCPU.py "$PLAN" alias29_lean.jsonl ../leanmetrics/runs.jsonl
python3 -B -m unittest test_Uniform2753BuildOverlap
```

The overlap report propagates target membership once in reverse dependency order. The unique cost of a module belongs to a target only if no other target imports it. Run the planner again when the final targets are available.

## Page proof experiments

The six first pages for loads 9 and 10 across three widths passed in one Lean process with a common conversion lemma. The six original checks used 81.31 CPU-seconds in total. The batch used 23.48 CPU-seconds and 6.53 GiB. These are historical comparisons under differing machine load. The pilot used short pages so extrapolation to heavier pages would be optimistic.

Uniform2753PanelOverlay.py takes a separate output directory. It keeps the original arithmetic checks and declaration types, replaces 2,040 case splits with calls to five shared lemmas, and groups 400 page modules into 100. The 20 special final pages are unchanged. This saves 396,338 raw bytes before archive processing. Keep the generated versions separate from the original imports. Recheck all load consumers before switching. No time savings are booked in the forecast.

The second six-page version used one kernel check of a list and recovered each individual theorem by membership. It passed in 22.74 CPU-seconds and 6.84 GiB. The observed 0.74 CPU-second difference between the two combined versions is too small to claim a reliable speed difference. The large improvement is consistent with reusing imports and a common conversion proof. Use Uniform2753PanelBench.py with the local wait4 log to compare the two versions. The separate variants define the same public declarations and must be built in isolation.

The five range lemmas passed in 21.15 CPU-seconds total. Count that cost once when timing the larger batches. The overlay generator checks unchanged declaration signatures and unchanged arithmetic proof lines. This check supplements the Lean replay. Build the overlay against the original special final pages, omitting the original 400 replaced page modules from the imported graph.

The first mixed batch (load 10, width 16, pages 0–3) passed in 148.85 CPU-seconds versus 153.47 separately, with a 7.20 GiB peak. The difference is 4.63 CPU-seconds before charging 21.15 CPU-seconds once for the shared lemmas. The first mixed batch alone therefore costs more with compilation of the lemmas included. Reuse across at least five such batches would be needed to offset the one-time cost at that rate. No extrapolation is included in the forecast.

Linux cross-check from Dan, B1 update 5bca490c. All 272 Recover modules passed. For the 258 matched modules Linux used 1,647 versus 1,755 CPU-seconds on Darwin. Peak memory was about 16% higher at the median. Recheck large jobs on Linux before relying on local memory peaks.

The original load10 consumer also passed with the first four original imports replaced by Uniform2753PanelBatch10Part0. The theorem body is unchanged. This tests one batch and one downstream consumer. The other 99 batches have not yet been replayed. Uniform2753PanelBench.json records these timings separately.
