# FastEnd sparse compilation measurements

The sparse evaluator was introduced at `115270e05d536404017f8448e07feb65c8134b4a`. Its parent is `752b4c1cabb80f68be7993ab50bab8ba8622f7c9`. A clean build of the unmodified sparse commit stopped before Slice00. The four induction steps at lines 150, 164, 174 and 184 refer to both `Alphabet.total` and `FastRows.total` when Lean resolves an unqualified simplifier argument. Qualifying the name alone leaves unsolved goals because the simplifier also expands the inner fixed-size totals and loses the induction hypothesis's pattern.

The proof repair uses the outer successor equation once before applying each induction hypothesis. Its seven added and six deleted lines affect four proofs. The evaluator, data and theorem statements match the original sparse commit. The integration patch is `6a5e38f3945e59cc000304b03f2f9d6c2c02f3e3` on `bramcohen/fastend-sparse-proof`, based on `10e39834318fe691d0337d35346a7355fdb565a2`.

## Reproduce

Use the pinned Lean 4.33.1 toolchain and the package revisions recorded in the commit's `lake-manifest.json`. Build `FastEndSparse9_2752` and `FastEndBookSlice00` in the repaired checkout with `UNIFORM_LEAN_THREADS=1 python3 -B tools/build.py --timings FastEndSparse9_2752 FastEndBookSlice00` under the trusted dependency environment. The local integration closure has eight modules and two external imports. Measured outputs from that build listed only `propext` for the evaluator equivalence, `slice00Ok` and `book029Ok`. The integration alphabet representation differs from the historical timing pin, so the timings below use the original alphabet in both treatments.

For a paired timing on the original alphabet, use clean local outputs for each treatment. Use the exact parent for the unoptimized treatment and apply just the repair hunk to the sparse pin for the optimized treatment. Build the dependencies in import order before timing each target with GNU `/usr/bin/time -v` and Lean `--threads=1`. Both treatments use the same installed external package objects. The runner was arm64 Linux with a two-CPU cgroup quota, 24 GiB memory cap and zero swap. The table's elapsed time and process peak RSS come directly from the time tool. Process RSS and cgroup memory charge measure different quantities.

The historical pin's book imports 20 slices, from Slice00 through Slice19. Slice00 also produces `book029`. Slice01 through Slice14 each generate one ordinary row. Later slices generate between two and six rows. A first-slice-only factor cannot establish the total savings across those units.

## Measured results

All 20 repaired sparse slices compiled. The sum of their measured per-invocation wall times is 543.17 s. Including the sparse helper and book core gives 554.88 s. This sum measures serial module work. Full-certificate scheduler wall time remains unmeasured.

| Lean module | Measured elapsed s | Measured peak process RSS KiB |
|---|---:|---:|
| `FastEndBookCore2752` | 0.71 | 1,101,172 |
| `FastEndSparse9_2752` | 11.00 | 2,292,220 |
| `FastEndBookSlice00` | 24.77 | 4,059,456 |
| `FastEndBookSlice01` | 34.45 | 3,991,232 |
| `FastEndBookSlice02` | 24.67 | 3,896,444 |
| `FastEndBookSlice03` | 30.15 | 3,803,480 |
| `FastEndBookSlice04` | 29.67 | 3,708,332 |
| `FastEndBookSlice05` | 28.22 | 3,613,620 |
| `FastEndBookSlice06` | 25.36 | 3,520,444 |
| `FastEndBookSlice07` | 22.62 | 3,374,208 |
| `FastEndBookSlice08` | 23.39 | 3,279,104 |
| `FastEndBookSlice09` | 25.83 | 3,183,772 |
| `FastEndBookSlice10` | 18.25 | 3,084,372 |
| `FastEndBookSlice11` | 19.14 | 2,987,076 |
| `FastEndBookSlice12` | 19.30 | 2,891,204 |
| `FastEndBookSlice13` | 20.75 | 2,798,048 |
| `FastEndBookSlice14` | 19.03 | 2,702,336 |
| `FastEndBookSlice15` | 43.72 | 3,989,424 |
| `FastEndBookSlice16` | 40.81 | 3,612,552 |
| `FastEndBookSlice17` | 38.05 | 3,180,420 |
| `FastEndBookSlice18` | 31.27 | 3,575,836 |
| `FastEndBookSlice19` | 23.72 | 3,197,448 |

The original sparse checkout failed during its helper invocation after 11.54 s with 2,283,764 KiB peak RSS. It produced no valid sparse Slice00 timing. With the proof repair, the pilot and the pinned integration build both succeeded.

Both parent controls are right-censored. Slice01 was still running at a
measured 3,246 s process-elapsed sample when its one-hour cgroup unit later
expired. That unit also ran two optimized sample builds before the parent
invocation. Slice00 was still running at a measured 7,181 s process-elapsed
sample. Its independent two-hour cgroup unit expired while Slice00 was still
building. The Slice00 unit included prerequisites, so the process sample
provides the lower bound for that module.

The two observed parent slices together consumed at least 10,427 s of serial
module elapsed time. This exceeds the entire repaired sparse helper, core and
20-slice sum by at least 9,872.12 s on this runner. Exact parent completion
times, x86-64 venue measurements and the full packed replay remain open.
[Timing records](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554#issuecomment-8295833630).
