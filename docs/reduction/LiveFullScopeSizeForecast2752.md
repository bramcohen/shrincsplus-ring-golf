# Live full-scope size forecast

This note records the first pin of the live package ledger requested on [coordination issue #560](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8311368503). Future green-base pins should update the measured anchor, replace integrated leaf allowances with observed packed deltas, and record signed estimate errors against this ledger.

At green-base `90500873eea4f47685d113e02d703c30bc468c7b`, the midpoint is **12,618,313 B over** the 33,554,432 B cap, a change of more than 100 KB from the morning's conditional **156,084 B under** figure. This measured candidate gives **no credit for unimplemented provider/front/Alt cuts**, so it is not a matched measurement of that old route model. The prior `58939baf0d5969e40b1c3387ba0672ea11abcb51` candidate is an ancestor. The green-base move changed four existing Lean files and increased the matched final venue package by **598 B measured** with no file-count change; none of the 20 leaf allowances below was replaced.

Measured anchor: green-base `90500873eea4f47685d113e02d703c30bc468c7b`, packer v18 `b5462f3e06c9c7ff8faab73b93014f8383461796`, `PYTHONHASHSEED=2`, Python 3.14.10, S2 `--emit-venue`, root `Uniform2752CertificateWithWalk.images2752_certificate_with_walk_and_pairs`. The pinned source verifier reports **44,337,244 B / 571 entries** and only the 32 MiB error. Packer raw input is **67,402,766 B / 14,706 files** with 15 missing local imports; an independent tracked import scan counts **67,432,953 B / 14,713 files / 15 missing imports**. R4 retained **57,787,974 B / 13,754 files**. The reduced certificate closure is contained in this walk root. These are source/package measurements, not a clean Lean build or kernel proof.

The leaf ledger freezes the 20 blank-SHA leaves at main checklist `b839e26d8`. Main recorded `R.13.7.u24/u25` as written off this measured root. Their source changes are **12,774 / 8,922 raw B measured** at `7148caf962f0` / `bc31490e116e`, but they have **no measured packed delta on green-base `90500873ee`**; their allowances remain until an integrated tip can be packed. `R.13.7.u23` was also written on an owner branch after this snapshot and is likewise not in the measured root. Each leaf range below is a planning estimate for additional packed proof bytes, not a proven ceiling.

| Component | Measured packed B | Estimated packed B low / mid / high |
| --- | ---: | ---: |
| Existing walk certificate + `images2752` venue output | 44,337,244 | 0 / 0 / 0 |
| `CERT.ASM.u15` | 0 | 2,000 / 8,000 / 24,000 |
| `CERT.ASM.u16` build/axiom audit | 0 | 0 / 0 / 0 |
| `CERT.3.2.7.0.u4` | 0 | 6,000 / 20,000 / 50,000 |
| `CERT.3.2.7.0.u5` | 0 | 6,000 / 20,000 / 50,000 |
| `CERT.3.2.7.0.u7` | 0 | 6,000 / 20,000 / 50,000 |
| `CERT.3.2.7.0.u8` | 0 | 6,000 / 20,000 / 50,000 |
| `CERT.3.2.7.0.u9` | 0 | 3,000 / 10,000 / 30,000 |
| `R.12.2.u4` | 0 | 8,000 / 26,000 / 60,000 |
| `R.12.2.u6` | 0 | 3,000 / 10,000 / 30,000 |
| `R.12.5.u1` | 0 | 7,000 / 22,000 / 55,000 |
| `R.12.5.u2` | 0 | 8,000 / 26,000 / 60,000 |
| `R.12.ASM.u4` | 0 | 5,000 / 16,000 / 40,000 |
| `R.13.6.2.u2` | 0 | 9,000 / 30,000 / 70,000 |
| `R.13.6.2.u3` | 0 | 6,000 / 20,000 / 50,000 |
| `R.13.6.2.u4` | 0 | 8,000 / 26,000 / 60,000 |
| `R.13.6.2.u5` | 0 | 6,000 / 20,000 / 50,000 |
| `R.13.7.u23` | 0 | 6,000 / 20,000 / 50,000 |
| `R.13.7.u24` (written off tip; packed delta pending) | 0 | 5,000 / 16,000 / 40,000 |
| `R.13.7.u25` (written off tip; packed delta pending) | 0 | 5,000 / 16,000 / 40,000 |
| `R.13.8.1.u8` | 0 | 4,000 / 12,000 / 30,000 |
| Existing but unreached reader/visible port: 335 tip modules, **1,476,516 raw B measured** | 0 | 738,258 / 974,501 / 1,181,213 |
| 15 missing imported sources (raw allowance 200/300/500 kB) | 0 | 100,000 / 198,000 / 400,000 |
| Additional premise discharge and final no-hypothesis assembly | 0 | 100,000 / 300,000 / 700,000 |
| Future export/replay changes beyond the current measured venue output | 0 | 2,000 / 5,000 / 16,000 |
| **Full-scope total B** | **44,337,244** | **45,386,502 / 46,172,745 / 47,523,457** |
| **Bytes over 33,554,432** | **10,782,812** | **11,832,070 / 12,618,313 / 13,969,025** |
| **Venue entries vs 1,000** | **571 / 1,000** | **588 / 602 / 634 of 1,000** |

The unreached port's 335 modules are all already present on `58939`; its packed estimate applies 50/66/80% to their measured raw bytes (the matched whole-package packed/raw ratio is 65.75%). The 15 absent imports use stated raw allowances and the same conversion. Leaf, premise, and future export ranges are explicit planning allowances; file increments are estimated from current pack density and possible new source modules. The high column is a scenario, **not an upper bound**. The current export is already in the measured anchor. No hypothetical route savings are booked.

Next refresh will use the next announced green-base candidate. I will replace a leaf allowance and record its signed estimate error only when its source reaches the measured root under the same packer and root settings; off-tip raw source changes are tracked separately until then. Open gaps include 15 missing imports, unproved certificate premises, full Lean build, kernel/axiom checks, and size headroom.

## Reproduction and provenance

The earlier candidate was a local integration commit in the lead's shared workspace. The current pin is the published `bramcohen/green-base` ref. The packer is the published `bramcohen/neon-3-pack2752-v18` commit. The measurement used macOS Python 3.14.10 with hash seed 2 and the following command from the v18 packer worktree:

```sh
PYTHONHASHSEED=2 python3.14 -B tools/pack2752.py \
  --git-ref 90500873eea4f47685d113e02d703c30bc468c7b \
  --roots Uniform2752CertificateWithWalk \
  --root-decls images2752_certificate_with_walk_and_pairs \
  --mode s2 --emit-venue \
  --venue-cert-decl Uniform2752Certificate2752.images2752_certificate_with_walk_and_pairs \
  --out-dir <empty-output-directory> --summary-json <summary-path>
python3.14 -B <pinned-verifier>/check_submission.py <output-directory>
```

The pinned verifier copy's `check_submission.py` SHA-256 is `421e7333407b8298d80257d354b3d0c5b26474ee303134e71e1fc2048842636f`; it returned `{"bytes":44337244,"files":571,"errors":["submission exceeds 32 MiB"]}`. The full package output includes the current `claim.json` and `Solution.lean`, so the export/replay row budgets only future changes. The packer output retained `debug.skipKernelTC` settings and was not kernel-checked here. The source scan and full Linux build are separate outstanding gates.

The 15 missing local import paths at this pin are `Uniform2754ChainRadiusProofJointShiftLight{DueMenus,FiveFlat,FiveMenus,Quote16,Quote32,Quote64}`, `Uniform2754ChainWarmProof{Four,FourCore,FourRates,TraceRootRates}`, and `Uniform2754HighSourceOrbitFirstLoad{29,30,41,52,63}` (all under `src/` with `.lean` suffix). Missing-source allowances are estimates, not source measurements. The 335 existing off-root frontier modules consist of 331 modules from `ReaderRowCharges2752` (1,466,920 raw B) and four from `Uniform2752NonceVisibleDesk` (9,596 raw B), deduplicated against the measured walk closure. Their raw bytes are measured with `git cat-file` on green-base; their future packed contribution is estimated. The full-scope root and file count may change when the final no-hypothesis theorem is wired.
