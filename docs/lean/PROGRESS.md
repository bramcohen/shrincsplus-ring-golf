# Lean Proof Checklist Progress Series

Tracks leaf-level checklist progress over time (at most one row per hourly refresh). Counts come mechanically from `python3 -B tools/checklist.py --render` (`PROGRESS COUNTS: total/built/audited_not_built/written/unwritten/at_risk`).

- **Live checklist:** [CHECKLIST.md](CHECKLIST.md) (generated from [checklist.toml](checklist.toml))
- **Submission overview:** [docs/CHECKLIST.md](../CHECKLIST.md)

| Time (UTC) | Total | Built | Audited (not built) | Written | Unwritten | At risk | Δ Total | Δ Built | Δ Audited | Δ Written | Δ Unwritten | Δ At risk | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 2027-01-02 ~06:30Z | 199 | 0 | 113 | 45 | 41 | 7 | — | — | — | — | — | — | Baseline after `bf00ea734a` (`UNITS` splits) |
| 2027-01-02 ~07:55Z | 219 | 0 | 112 | 54 | 53 | 6 | +20 | 0 | -1 | +9 | +12 | -1 | Split `CERT.ASM` (16u, `g6m42`), `CERT.3.2.6.0` (4u, moved to `astra-w17`, defect fixed in `8e9ad14dcf`), `R.13.3` (3u, `g6r7` C2 paper repair) |
| 2027-01-02 ~08:55Z | 244 | 0 | 218 | 6 | 20 | 6 | +25 | 0 | +106 | -48 | -33 | 0 | Split `R.13.7` (26u); overnight audits by `neon-2` (54), `neon-1` (34), `carbon-1` (13), `carbon-2` (10), `neon-3` (9); `g6m42` `CERT.ASM.u6-u14` + `R.13.8.1.u1-u4/u6-u7` + `R.13.6.2.u6-u9`; `g6elm` `R.12.3/4/5/ASM` |
| 2027-01-02 ~09:55Z | 244 | 1 | 219 | 4 | 20 | 6 | 0 | +1 | +1 | -2 | 0 | 0 | **First checked `[xW xB xA]` leaf** (`CERT.ASM.u9` `ReaderScalarGrid2752` @ `83565c01fa`, job `20270102T090022-g6m42-scalar-u9`); `0` unaudited written leaves (`4` written are already-audited `NOT SOUND`); **GREEN BASE** live (`bramcohen/green-base` @ `b6b8a0fe57`) with `P-20270102T092631-primary-green-full-cert` running + 46 small 1-unit green jobs queued (`neon-2` queued 5 covering 8 `premises=[]` leaves); `neon-2` audited `CERT.ASM.u13`, `L.4.1`, and `g6m42` follow-ups (`R.13.6.2.u8/u9`, `CERT.ASM.u6/u8` live lists, `CERT.ASM.u15` conditional, `R.13.8.1.u7` thresholds) |
| 2027-01-02 ~10:55Z | 244 | 2 | 218 | 4 | 20 | 6 | 0 | +1 | -1 | 0 | 0 | 0 | **2nd checked `[xW xB xA]` leaf** (`L.4.1` `FastEndDP2752` @ `4c317b7991`, job `20270102T101809-g6m42-g8-fastend`, axioms `[propext, Quot.sound]`); green-base dependency repairs passed VM (`Alias29PinWeightData`, `SignLogHT3WalkDraw2752`, `FastEndDP2752`, `Uniform2752FrontBuckets`, `Alias29Trial`, `Heavy*`) and were audited `SOUND` by `neon-2` along with `g6m42`'s `History`/`Joint`/`Param`/`rank`/`pool` repairs and `R.13.6.2`/`R.13.8.1`/`CERT.ASM.u15` quota/exchange/common-desk follow-ups (`88` total `neon-2` audits); `neon-2` withdrew 4 waiting jobs blocked on `Alias29PinWeightData` to clear the queue for green-base v2 |
