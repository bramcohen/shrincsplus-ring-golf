# Lean Proof Checklist Progress Series

Tracks leaf-level checklist progress over time (at most one row per hourly refresh). Counts come mechanically from `python3 -B tools/checklist.py --render` (`PROGRESS COUNTS: total/built/audited_not_built/written/unwritten/at_risk`).

- **Live checklist:** [CHECKLIST.md](CHECKLIST.md) (generated from [checklist.toml](checklist.toml))
- **Submission overview:** [docs/CHECKLIST.md](../CHECKLIST.md)

| Time (UTC) | Total | Built | Audited (not built) | Written | Unwritten | At risk | Δ Total | Δ Built | Δ Audited | Δ Written | Δ Unwritten | Δ At risk | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 2027-01-02 ~06:30Z | 199 | 0 | 113 | 45 | 41 | 7 | — | — | — | — | — | — | Baseline after `bf00ea734a` (`UNITS` splits) |
| 2027-01-02 ~07:55Z | 219 | 0 | 112 | 54 | 53 | 6 | +20 | 0 | -1 | +9 | +12 | -1 | Split `CERT.ASM` (16u, `g6m42`), `CERT.3.2.6.0` (4u, moved to `astra-w17`, defect fixed in `8e9ad14dcf`), `R.13.3` (3u, `g6r7` C2 paper repair) |
| 2027-01-02 ~08:55Z | 244 | 0 | 218 | 6 | 20 | 6 | +25 | 0 | +106 | -48 | -33 | 0 | Split `R.13.7` (26u); overnight audits by `neon-2` (54), `neon-1` (34), `carbon-1` (13), `carbon-2` (10), `neon-3` (9); `g6m42` `CERT.ASM.u6-u14` + `R.13.8.1.u1-u4/u6-u7` + `R.13.6.2.u6-u9`; `g6elm` `R.12.3/4/5/ASM` |
