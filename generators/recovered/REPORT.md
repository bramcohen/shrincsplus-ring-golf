# Recovered scratch generators: report

Survey date 2026-12-17. Everything under `<leader scratch>` was read only. The copied sources are listed in `MANIFEST.md`. Paths without a leading `/` are relative to trade2755.

## 1. Rate banks `rates28b0..rates28b5`

**Found. The generator is `Uniform2754ChainPrefixProofAllDegrees.cpp`, and that file is already in trade2755.** It is 2,440 bytes and was committed in bd1d59709 on 16 Dec at 03:21. No copy of the source is in `<leader scratch>`. The compiled binary is `<leader scratch>/primaryStates/all` (84,000 bytes, built 16 Dec 03:10:47). Its embedded strings name `Uniform2754ChainPrefixProofAllDegrees.cpp` and its assertions (`argc==3`, `0<=only&&only<6`, `q>=0&&q<D`). The banks were written between 03:12:52 and 03:15:43 on 16 Dec.

**Command and input:**

```sh
all 28 b < /tmp/chainbinsEdge.snj78Zwm/ordinary.dat > rates28b$b   # b = 0..5
```

The input `ordinary.dat` is the 6-block "end" version: 19,825,347 bytes, md5 73e395de…. The 5-block copies in primaryLateLow, pack_high and directfixpt do not work for this.

**Checked by rerunning it today.** Each output was compared with `cmp` and matched byte for byte:
- `rates28b0` and `rates28b2`, made by the original binary `<leader scratch>/primaryStates/all`.
- `rates28b5`, made by a fresh compile of the repo's `Uniform2754ChainPrefixProofAllDegrees.cpp` (C++17, Boost.Multiprecision). It took 203 s.
- `rates28b3`, made by the same fresh compile. It took 63 s. `rates28b1` and `rates28b4` were not rerun.

The low-degree banks `primaryStates/rates3..rates8` come from the sibling program `Uniform2754ChainPrefixProofLow.cpp`, also in the repo (D=7, int256). Its binary is `<leader scratch>/primaryStates/low`, built 02:13:44, and `low 3 < chainbinsEdge/ordinary.dat` reproduces `rates3` exactly. `rates7` and `rates8` need q≥7. That is beyond `Low.cpp`'s `D=7` assertion, so they presumably came from an edited copy (guess). The two programs differ only in D, the integer type, and the `only` block filter.

### What the program computes

- **Input on stdin.** `ordinary.dat` holds one coefficient record per (block 0..5, flag 0/1, mask, out 0/1). Masks are 0 only when flag=0, and run in steps of `1<<max(0,4-block)` over 0..15 when flag=1. Each record starts with a header `L r`, where r is the radix: 255 for blocks 0–3, 1445 for block 4 and 2025 for block 5. L rows follow. Each row is `one two a b c d e f` followed by a `(drop, keep)` pair for each set bit of the mask. The same layout is read by `tables()` in `pack_high_k.inc`, and it is written by `pack_high_prep.py` (see §2).
- **State and recurrence.** For each row, set A(s) = `one`·(16 if mask else 64). Multiply it by the linear factor `(drop·64r + keep·64r·s)` for each masked label. `step(p,m,a,b)` multiplies polynomial p by (a + b·s). Then, for k = 0..q, x = h..q, y = l..q with k+x+y ≤ q, where h = 2·popcount(mask&3) and l = 2·popcount(mask>>2):
  - accumulate `fact(x,h)·fact(y,l)·C[s]` into `totals[mask&1][out][t][k][x][y][s]`, with t = (mask ? 2 : flag);
  - between iterations multiply by (e + f·s) for y, (c + d·s) for x and (a + b·s) for k.
  - Here fact(x,h) = x(x−1)…(x−h+1). This is the exact polynomial in the outgoing count s of the thinning kernel for k kept, x early and y late labels. All arithmetic is exact (`cpp_int`).
- **Output, one line per (k, x, y, i, o, t):** `block radix k x y i o t v_0 … v_{k+x+y}`. Here i = mask&1 is the incoming flag, o = out, and t ∈ {0, 1, 2}. Row t=1 is stored as (flag-1 total − flag-0 total)/2, asserted even and non-negative. Row t=2 is the masked (hit) total. `Uniform2753JointReplay.cpp` reads this as `b rad k e l i o t` followed by coefficients, and stores the nonzero entries as `rates[m][k][e][l][i] -> (o, t, s, v)`. That matches the description in the question.
- **Repo copies of the banks.** These are `Uniform2753Rates28b0..5.xz` (commit 6ce74de33, 08:33). They were compressed from the `/tmp` files, and `uniform2753_prices.sh` decompresses them.

## 2. Decks: `guard.cpp` and `many.cpp`

### The copies

| File | Bytes | md5 | Made by (repo script) |
|---|---:|---|---|
| `<leader scratch>/primaryLateLow/many.cpp` | 6,158 | b4496f23… | `Uniform2754ChainRepairPhysicalEndBuild.py WORK late` |
| `<leader scratch>/chainbinsEdge.snj78Zwm/many.cpp` | 6,168 | c6e58677… | `Uniform2754ChainRepairPhysicalEndBuild.py WORK end` |
| `<leader scratch>/chainbinsEdge.snj78Zwm/guard.cpp` | 6,164 | 4f7bbaf0… | `Uniform2754ChainRepairPhysicalEndGuard.py WORK`, which rewrites that dir's many.cpp |
| `<leader scratch>/directGapGuard/guard.cpp` | 8,593 | 13410246… | `Uniform2754ChainDirectFixGap.py`, which templates `Uniform2754ChainRepairLoss.py` |
| `<leader scratch>/directGapGuard2/guard.cpp` | 8,622 | 7df11b87… | same as above |

There are two unrelated programs called `guard.cpp`.

**A. The many/guard prefix-deck family** (primaryLateLow and chainbinsEdge). The three files share one skeleton, which `EndBuild.py` derives from the repo's `pack_high.cpp`:

- **Includes.** They include `pack_high_k.inc`, which provides:
  - `tables()`, which reads `ordinary.dat` into `K[block][e][out][hit]`;
  - `special()`, which reads `rank.dat` into the lagged kernels `Z[block][lag][e][out]`;
  - `step`.
- **Inputs.** They read `rates.dat` into `g[3][…]`, with three widths u = 16, 32, 64.
- **stdin.** Lines `layer q eps` from `cases`.
- **State.** `A->a[e][ix[k][x][y][z]][tag]` is the probability mass over the pending flag e, the counts (k, x, y, z) and a 27-valued tag. The initial state is binomial(q, 1/u) in k.
- **Loop.** For each block j, the code thins each state with a per-key polynomial (`Activation`) in the rate for block j. It then pushes through the kernel K for that block, giving the next state B. When the block ends at the right date, lagged "hold" mass goes through Z into `post[lag]`. `charge()` then builds the cost polynomial `cost[lag][k][m][f]` for m = 3..10.
- **stdout.** Lines `t u q k 0 m cost_f…`, with each value multiplied by g[layer][t]^m. This output is the `rows` / `guardrows` file.
- **stderr.** Lines `u q j skipped` give the mass dropped below eps (`log` / `guardlog`).

What the diffs show:

- **primaryLateLow `many.cpp` ("late").** 5 blocks (`K[5]`). Block loop j<8, block index 1+layer or 4. Dates t = 27..32. `rates.dat` read up to j ≤ 32 (`g[3][33]`). Early-slot x labels use `2<<tx`. Holds are charged for every j<8.
- **chainbinsEdge `many.cpp` ("end").** 6 blocks (`K[6]`, `Z[6]`). j<9, with block 5 at j==8. Dates t = 33..36. `g[3][37]`. x labels use fixed 8. Holds and charges only at j==8.
- **chainbinsEdge `guard.cpp`.** This is many.cpp with the `EndGuard.py` replacements:
  - j<11, block 5 for j≥8, holds and charges for j≥9;
  - dates t = 37..44, `g[3][45]`;
  - the cost factor is fixed at g[layer][36];
  - the label rates are fixed at `add(z,8,8,8)`, `add(y, j==9?8:16 …)` and `add(x,16,16,16)`.

  So it covers the last two prefix stages, the "guard" pilot.

**`Uniform2754ChainPrefixProofSweep.py BASE` must be pointed at `<leader scratch>/chainbinsEdge.snj78Zwm`.** I ran its splice-and-replace section (lines 10–67, everything before compiling) against each directory:
- chainbinsEdge: every `assert src.count(...)` passes.
- primaryLateLow: fails, because it has no guard.cpp.
- directGapGuard2: fails, because it has no many.cpp.

The splice inserts many.cpp's `add(z,max(…` early-slot block into guard.cpp for j==8. `Uniform2754ChainOrderedProofNativeRounded.md` and `NativeTail.md` also hard-code `base=/tmp/chainbinsEdge.snj78Zwm`. The other repo scripts that rewrite guard.cpp and many.cpp take the same base as `argv[1]`: PrefixProof{Clip,Cut,Fallback,Group,Pilot,Recent,Tag,Sizing}, OrderedProof{Corner,Inactive}.

**Correction on the deck tables.** Sweep.py itself prints only a diagnostic CSV (`width,q,threshold,full,stop,selected,states,terms,keys`) and writes no Lean. The Lean decks are emitted elsewhere:
- `Uniform2754ChainPrefixProofSimple.py` (Simple4U*) and `…Middle.py` (Middle5U16) both use `Uniform2754ChainPrefixProofLow.price`. That reads `ROOT/rates{n}` and `ROOT/mass.csv`, which live in `<leader scratch>/primaryStates`, plus `Uniform2754ChainPrefixProofStates.csv` and `…NativeQ{n}Page.csv`.
- `…LeanOnly.py` emits the LeanOnly modules.
- The upstream cutoffs and states come from `Uniform2754ChainPrefixProofStates.py BASE`. It compiles the many/guard splice via NativeBadges → NativeTiers, with BASE = chainbinsEdge.
- `primaryStates/mass.py` appears to be the variant that writes `mass.csv`. This is a guess from its header and timestamp, 02:15.

**Where the A-family inputs come from.** All of them are written by `pack_high_prep.py`, which `EndBuild.py` executes:

| Input | Written by | Notes |
|---|---|---|
| `ordinary.dat` | `signed()` from `offblock_normalize.py` / `d03_split` | `end` mode adds block (8,0) as block 5 |
| `rank.dat` | the `pair_second_prefix.py` excerpt | |
| `rates.dat` | `unified_small.g(u,t)` | 3 widths × 36 dates in end mode, × 32 in late mode |
| `top.in` | `multi_deep_top.law` | |
| `pack_high_k.inc` | `offblock_advanced.cpp` excerpt | `EndBuild` patches it to 6 blocks |
| `cases` | `EndBuild.py`, from `alias29_high_totals.csv` | |

Everything except `ordinary.dat`, `rank.dat` and the outputs (`rows`, `guardrows`, `inactive.rows`, `corner.rows`) was small enough to copy: `cases`, `rates.dat`, `top.in`, `pack_high_k.inc`, `length*` and the scripts are in `recovered/chainbinsEdge/` and `recovered/primaryLateLow/`. `pack_high_k.inc` differs between dirs: 5 blocks in primaryLateLow and pack_high, 6 blocks in chainbinsEdge, and a 4-output variant in directfixpt.

**B. directGapGuard / directGapGuard2 `guard.cpp`, a stress replay.** This is the "direct gap guard" generated by `Uniform2754ChainDirectFixGap.py FRESH /tmp/high_extend/norm /tmp/primaryCapTrial16`.

- **Template.** `Uniform2754ChainRepairLoss.py`, with safety factors 1.000001 and 1e-8 inflated into `one`.
- **Includes.** `fees.h`, taken from `-I /tmp/high_extend/norm`. It is not in the guard dirs.
- **Input.** stdin `in` = `tail.in` + `@` + `mom.in`. `tables()` reads the 9-block K plus the center/tail/tight Cell grids; after `@`, `initShort()` reads `shortK`.
- **Loop.** For hard-coded ids (u = 16/32/64, q = 29..73) it runs j<7 blocks over a sparse `unordered_map` state keyed (k, x, y, z, tag, e), with a Maclaurin tail bound.
- **stdout (`classes.txt`).** `u q class recent high mid mass`.
- **stderr (`loss.txt`).** `u q j prior loss skip tailBound`.

The two copies differ in one line: directGapGuard2 adds `cin.exceptions(ios::failbit)`. Checked:
- `directGapGuard2/in` is exactly `norm/tail.in` + `@` + `norm/mom.in`.
- `directGapGuard/in` starts with `norm/pairs.in` instead of tail.in. That is a wrong input, which explains why its `classes.txt` and `loss.txt` are empty. The DGG2 rerun added the failbit check.

## 3. `pack_high_more` inputs: `mom.in`, `tail.in`, `high.cache`

**Not in pack_high, pack_high_p or directfixpt. They are in `<leader scratch>/high_extend/norm`** (built 13 Dec):

| File | Bytes |
|---|---:|
| `tail.in` | 19,466,608 |
| `mom.in` | 9,444,481 |
| `high.cache` | 115,694,352 |
| `fees.h` | 582 |
| `pairs.in` | 19,222,947 |

`<leader scratch>/high_extend/nret` has a larger N=38 variant: `tail.in` 22,852,097 bytes, `high.cache` 329,454,352 bytes, `fees.h` 20,404 bytes, and no `mom.in`. It does not match pack_high_more.

**pack_high_more needs the norm set.** `pack_high_more{0..3}.cpp` run `data(false)`, which reads `high.cache` from the working directory, and `initShort()`, which reads `mom.in` from stdin, and they `#include "fees.h"`. The four copies differ only in their id list. Lines 1–135 are identical to `norm/mom.cpp`. The array sizes, `K[9][2][2][2][120000]` plus three 99³ Cell grids with 8-byte long double on arm64, give exactly 115,694,352 bytes. So the norm `high.cache` is the matching one.

**What writes them:**
- `tail.in` and `fees.h`: repo `high_cap_inputs.py OUT`, from `OUT/pairs.in`, using the `d03_split.py` coefficient law.
- `high.cache`: `compute`, built from `norm/compute.cpp`, where `main(){data(true);}` reads `tail.in` on stdin. `high_cap_inputs.py` line 51 runs it.
- `mom.in`: repo `high_moment_gen.py WORK`.
- `pairs.in`: from the `d03_split.py` lineage. This is a guess; I did not trace the writer.

`norm/*.cpp`, `core.inc`, `d03_high.inc` and `fees.h` are copied to `recovered/high_extend/norm/`. The large data files are not.

## 4. Other generators of stored trade2755 Lean tables

These recovered scripts write `.lean` files. "Present" means the target is in trade2755 today.

| Script | Lean outputs | Present? |
|---|---|---|
| `primaryStates/Uniform2753SidesGen.py.src` (identical to the repo's `Uniform2753SidesGen.py`) | `Uniform2753SidesG01..28.lean` and the cost table | yes |
| `primaryStates/abstract.py` | `Uniform2753RunCongr.lean`, edits `Uniform2753ShareFive.lean` | yes |
| `primaryStates/share3.py` | `Uniform2753SameLateStep.lean`, edits `ShareFive` | yes |
| `primaryStates/frontfix.py` | `Uniform2753Front.lean`, `Uniform2754ChainFootprintSplitSuggest.lean` | yes |
| `primaryStates/intpilot.py` | `Uniform2753IntegerPage.lean`, `Uniform2753IntegerPilot.lean` | yes |
| `primaryStates/low.py` | `Uniform2754ChainPrefixProofLowSix.lean` | yes |
| `primaryStates/migrate53.py` | `Uniform2753Installed/Reference/Parity.lean` | yes |
| `primaryStates/spot.py` | `Uniform2753EightPages.lean`, `Uniform2753EightSpot.lean` | yes |
| `primaryStates/make_late.py` | `Uniform2754ChainLateProofH*.lean` / `Computed*.lean` | 28 H files present |
| `primaryStates/slim-copy.py` | `Uniform2753Slim*.lean` and a `Uniform2754Chain*` copy | Slim files present |
| `primaryStates/interior.py` | rewrites `Uniform2754OutsideTripleInteriorPacked.lean`; `Uniform2753ArchiveInteriorAudit.lean` | first yes, audit absent |
| `primaryStates/tracegen.py` | `Uniform2753ArchiveCompactText.lean` (compacts the Trace3U tables) | absent |
| `primaryStates/ed36/Uniform2754ChainFootprintDone.py` | `Uniform2754ChainFootprintReplay.lean` | absent |
| `Uniform2754ChainCompactArchive/scratch/prepared/Uniform2754ChainCompactFullPrepared.py` (identical to the repo copy) | `Uniform2754ChainCompactRows*.lean` and others | 15 Rows files present |

`primaryStates/b1.py`, `planB1.py` and `unitqueue.py` are Lean check queues, not generators.

The `primaryStates/*.lean.src` files are snapshots of Lean modules. Most are byte-identical to the trade2755 `.lean`. Two differ: `Uniform2753Ranges.lean.src` and `Uniform2753SidesGeo.lean.src`.

Other C++ in primaryStates (`grid.cpp`, `scaled.cpp`, `oldflag.cpp`, `spot.cpp`, `export7.cpp`, generated from `Uniform2753Opening.cpp` and `…NativeExact.cpp` by `mkGrid.py`) read the rate banks and print price totals. They do not write Lean.

By name, 319 of the 383 copied files have no file of the same name in trade2755. 13 are identical to one there. 13 share a name but differ: `audit.py`, `split.cpp`, `high_extend/high.cpp`, two `compare.py`, `…Tariff.py`, `ed36/…Footprint.py` and `…FootprintProject.py`, among others. The rest are `.src` snapshots.

## Notes

- I compiled one throwaway binary from the repo source in the session scratchpad and ran the existing `<leader scratch>/primaryStates/all` and `low` binaries, reading stdin and writing only to the scratchpad. Nothing under `<leader scratch>` outside the scratchpad was modified.
- Not covered: about 490 loose `.py`/`.cpp` files directly in `<leader scratch>`. `crp*.cpp`, `terminalguard.cpp` and others there were grepped for rate-bank writers and none write banks.
