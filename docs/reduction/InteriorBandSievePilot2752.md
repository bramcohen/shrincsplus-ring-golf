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
