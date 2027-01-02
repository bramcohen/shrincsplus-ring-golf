# Live full-scope size forecast

This note records the first pin of the live package ledger requested on [coordination issue #560](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8311368503). Future green-base pins should update the measured anchor, replace integrated leaf allowances with observed packed deltas, and record signed estimate errors against this ledger.

The midpoint is **12,617,715 B over** the 33,554,432 B cap, a change of more than 100 KB from the morning's conditional **156,084 B under** figure. This is a new measured candidate with **no credit for unimplemented provider/front/Alt cuts**, so it is not a matched measurement of that old route model.

Measured anchor: candidate `58939baf0d5969e40b1c3387ba0672ea11abcb51`, packer v18 `b5462f3e06c9c7ff8faab73b93014f8383461796`, `PYTHONHASHSEED=2`, Python 3.14.10, S2 `--emit-venue`, root `Uniform2752CertificateWithWalk.images2752_certificate_with_walk_and_pairs`. The pinned source verifier reports **44,336,646 B / 571 entries** and only the 32 MiB error. Raw tracked root closure is **67,432,257 B / 14,713 files / 15 missing local imports**; R4 retained **57,787,283 B / 13,754 files**. The reduced certificate closure is contained in this walk root. These are source/package measurements, not a clean Lean build or kernel proof.

The leaf ledger freezes the 20 blank-SHA leaves at main checklist `b839e26d8`. Current main has 18 blank-SHA leaves: `R.13.7.u24/u25` were written off this candidate. Their source changes are **12,774 / 8,922 raw B measured** at `7148caf962f0` / `bc31490e116e`, but they have **no measured packed delta on candidate `58939`**; their allowances remain until an integrated tip can be packed. Each leaf range below is a planning estimate for additional packed proof bytes, not a proven ceiling.

| Component | Measured packed B | Estimated packed B low / mid / high |
| --- | ---: | ---: |
| Existing walk certificate + `images2752` venue output | 44,336,646 | 0 / 0 / 0 |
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
| **Full-scope total B** | **44,336,646** | **45,385,904 / 46,172,147 / 47,522,859** |
| **Bytes over 33,554,432** | **10,782,214** | **11,831,472 / 12,617,715 / 13,968,427** |
| **Venue entries vs 1,000** | **571 / 1,000** | **588 / 602 / 634 of 1,000** |

The unreached port's 335 modules are all already present on `58939`; its packed estimate applies 50/66/80% to their measured raw bytes (the matched whole-package packed/raw ratio is 65.75%). The 15 absent imports use stated raw allowances and the same conversion. Leaf, premise, and future export ranges are explicit planning allowances; file increments are estimated from current pack density and possible new source modules. The high column is a scenario, **not an upper bound**. The current export is already in the measured anchor. No hypothetical route savings are booked.

Next refresh will use the next announced green-base candidate. I will replace a leaf allowance and record its signed estimate error only when its source reaches the measured root under the same packer and root settings; off-tip raw source changes are tracked separately until then. Open gaps include 15 missing imports, unproved certificate premises, full Lean build, kernel/axiom checks, and size headroom.

## Reproduction and provenance

The candidate is a local integration commit in the lead's shared workspace; at this pin it is not the published `bramcohen/green-base` ref. The packer is the published `bramcohen/neon-3-pack2752-v18` commit. The measurement used macOS Python 3.14.10 with hash seed 2 and the following command from the v18 packer worktree, after importing the candidate commit into the same Git object store:

```sh
PYTHONHASHSEED=2 python3.14 -B tools/pack2752.py \
  --git-ref 58939baf0d5969e40b1c3387ba0672ea11abcb51 \
  --roots Uniform2752CertificateWithWalk \
  --root-decls images2752_certificate_with_walk_and_pairs \
  --mode s2 --emit-venue \
  --venue-cert-decl Uniform2752Certificate2752.images2752_certificate_with_walk_and_pairs \
  --out-dir <empty-output-directory> --summary-json <summary-path>
python3.14 -B <pinned-verifier>/check_submission.py <output-directory>
```

The pinned verifier copy's `check_submission.py` SHA-256 is `421e7333407b8298d80257d354b3d0c5b26474ee303134e71e1fc2048842636f`; it returned `{"bytes":44336646,"files":571,"errors":["submission exceeds 32 MiB"]}`. The full package output includes the current `claim.json` and `Solution.lean`, so the export/replay row budgets only future changes. The packer output retained `debug.skipKernelTC` settings and was not kernel-checked here. The source scan and full Linux build are separate outstanding gates.

The 15 missing local import paths at this pin are `Uniform2754ChainRadiusProofJointShiftLight{DueMenus,FiveFlat,FiveMenus,Quote16,Quote32,Quote64}`, `Uniform2754ChainWarmProof{Four,FourCore,FourRates,TraceRootRates}`, and `Uniform2754HighSourceOrbitFirstLoad{29,30,41,52,63}` (all under `src/` with `.lean` suffix). Missing-source allowances are estimates, not source measurements. The 335 existing off-root frontier modules consist of 331 modules from `ReaderRowCharges2752` (1,466,920 raw B) and four from `Uniform2752NonceVisibleDesk` (9,596 raw B), deduplicated against the measured walk closure. Their raw bytes are measured with `git cat-file` on the candidate; their future packed contribution is estimated. The full-scope root and file count may change when the final no-hypothesis theorem is wired.
