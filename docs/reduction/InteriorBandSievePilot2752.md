# RL-25 sieve table build checks

The table representation and the proof that checks it are separate sources of
cost. A check split into rectangles still has to wait for its input to be
constructed. The public target in each namespace remains
`theorem rows_good : good i rows`, with the file's numeral for `i`.

## Source comparison

Measurements below come from [SieveBinsPilot2752.py](scripts/SieveBinsPilot2752.py).
Run `python3 tools/replay_notes.py SieveBinsPilot2752` on main. For the additional
source comparisons, run the following with the two integration commits available.

```sh
python3 -I -B docs/reduction/scripts/SieveBinsPilot2752.py \
  21240033c6e4b159e05fe442b754540d05ca4c29 \
  ff9c00504b83f79d38f083815fe86ccb07dfcb55
```

On main at 16679f7e8a the script counts 34 exports and 306 individual
`goodE` check statements. Comparing the prefix
`src/Uniform2752InteriorBandSieveBins*` with `git diff --name-only` against
1dfa117575c5e0b109d8c17a427be33a6da1cff9, the parent of 959493032a,
gives zero changed paths. In particular, main already has the historical
literal rows. The integration comparison finds the same 34 statement headers
on both commits. It checks the headers up to the proof assignment.

For Data5, the script reads the rectangle statements and their uses in
order. For each band, the original size part is the integer quotient of
the size by 12. The rectangle containing a given cell instead uses the
size quotient by 3 and the column quotient by 7. The corresponding
remainders select the position inside that rectangle. The last size block
keeps only sizes below 34. Enumerating with multiplicities gives exactly
2,142 cells, each once, across 108 rectangles. Both integration revisions
use these rectangles. The script also checks the nine applications of
`goodE_of_rects`. This source check cannot replace kernel verification.

## Prior VM evidence

[Cedar's report](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8307785888)
records per-module log measurements on ff9c00504b from job
`20270102T112940-Codex-Cedar-front-helpers-validpath`. All 34 data modules
exited successfully. Data0 took 71.06 s. Data5 assembly took 0.80 s, and
its 12 block checks took 3.32 to 9.26 s each with a maximum 1,746 MiB RSS.
The same job timed out in separate UniversalMenu modules. The measurements
cover the listed components only.

## Isolated Data5 measurements

Each job below requests only `Uniform2752InteriorBandSieveBinsData5`.
The queue summary gives the whole-job peak in MiB. Per-module times,
exit statuses and maximum resident sizes come from the VM module logs.

* On 21240033c6, job `20270102T131814-g6r7-rl25-data5-base` measured
  0.50 s for BinsRect. Data5Rows reached the 3,600 s limit with exit
  status 124 and 955,012 KiB maximum RSS. The job peak was 943 MiB.
  All 12 block checks were skipped. Data5Rows defines the rows with
  `eval% buildBinsRows 5` and contains no rectangle checks, so splitting
  the proofs further cannot resolve this timeout.
* On 2e89da4589, the Data5 file has the same Git blob as on 1dfa117575.
  Job `20270102T132609-g6r7-rl25-data5-old` passed. Data5 took
  274.13 s with 7,569,168 KiB maximum RSS. The job peak was 7,391 MiB.
  This comparison changes both row construction and proof layout.
* On 7bb2211531, only Data5Rows differs from 21240033c6. The row
  definition matches the historical one byte for byte, measured by
  comparing the lines from `noncomputable def rows` to the next blank
  line with `cmp`. The existing proof layout is unchanged. The module
  grows from 456 to 298,338 source bytes by `git ls-tree -l`. This
  measures raw source size before packaging.
  The comparison job `20270102T142156-g6r7-rl25-literal5` reached the
  rectangle modules. I withdrew it after counting 45 slice-memory
  requeues in `build.out`. It has no final kernel verdict.

## Literal repair

The Data5 repair at bd250f87e9 keeps the measured historical file and
removes the unused row and block modules and their Lake entries. This
avoids two modules defining the same `rows`. The other tables are
restored independently at 51318f4680. With both Git commits available,
the following comparison checks the combined source against the
historical files and measures the change in source bytes.

```sh
tree=$(git merge-tree --write-tree bd250f87e936250e48095e5e1e5806a3adff369e \
  51318f468004711091612d63d09efc01b0b93c04)
git diff --exit-code 1dfa117575c5e0b109d8c17a427be33a6da1cff9 "$tree" \
  -- 'src/Uniform2752InteriorBandSieveBinsData*.lean'
for rev in 21240033c6e4b159e05fe442b754540d05ca4c29 "$tree"
do
  git ls-tree -rl "$rev" src/ | awk \
    '/src\/Uniform2752InteriorBandSieveBinsData.*\.lean$/{s+=$4;n++}END{print n,s}'
done
```

The comparison finds zero differences against the historical Data files.
The green base has 47 Data files totaling 33,565 bytes. The combined
tree has 34 totaling 5,006,058 bytes. Packaging cost remains open.

## VM results for the literal repair

On bd250f87e9 the clean Data5 job `20270102T143628-g6r7-rl25-clean5`
passed with 27 reused modules, including the identical Data5 object.
The independent timing for that source is 274.13 s above. The zero peak
reported by the cached job is not a fresh measurement.

On 51318f4680 the other 33 modules all passed. Times below are measured
wall seconds from the individual VM logs, in the order of the indices.
Peak RSS in MiB comes from each job summary. Each job reported 30 modules,
26 reused, zero failures and zero private imports.

| Data indices | Wall seconds | Peak MiB | VM job |
| --- | --- | ---: | --- |
| 0, 22, 23 | 261.54, 200.77, 201.15 | 7814 | `20270102T142730-g6r7-rl25-bins0` |
| 1, 21, 24 | 255.68, 188.94, 108.59 | 7691 | `20270102T142730-g6r7-rl25-bins1` |
| 2, 20, 25 | 258.66, 186.97, 103.12 | 7656 | `20270102T142730-g6r7-rl25-bins2` |
| 3, 19, 26 | 264.11, 188.39, 106.32 | 7660 | `20270102T144515-g6r7-rl25-bins3` |
| 4, 18, 27 | 264.59, 184.64, 104.36 | 7654 | `20270102T144515-g6r7-rl25-bins4` |
| 6, 17, 28 | 390.19, 210.36, 102.00 | 7649 | `20270102T144515-g6r7-rl25-bins5` |
| 7, 16, 29 | 396.84, 282.77, 103.10 | 7712 | `20270102T144515-g6r7-rl25-bins6` |
| 8, 15, 30 | 262.19, 191.06, 104.26 | 7739 | `20270102T144515-g6r7-rl25-bins7` |
| 9, 14, 31 | 244.93, 179.09, 95.26 | 7823 | `20270102T144515-g6r7-rl25-bins8` |
| 10, 13, 32 | 231.91, 166.82, 68.38 | 7869 | `20270102T144515-g6r7-rl25-bins9` |
| 11, 12, 33 | 284.95, 203.89, 65.82 | 7810 | `20270102T144515-g6r7-rl25-bins10` |

Across all 34 modules the largest measured wall time was 396.84 s for
Data7. The largest job peak was 7,869 MiB. These are component bounds
observed during the sweep. They do not measure end-to-end build time.
The combined repair landed on the integration branch at
`17bcf6624d93cbfc9878737281ee295f191e1374`.
