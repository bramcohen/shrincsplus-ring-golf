# Rounded gap archive

Use the 42-bit upper rounding from [the gap replay](../../docs/Uniform2754ChainDirectFixGap.md).
The input directory must contain input.tsv, grid.tsv, sheets.tsv and projected42.tsv
from the same run of Uniform2754ChainRepairCost.cpp with --archive.
Keep both the archive and the generated Lean modules outside src.

    here=$PWD/generators/rounded
    (cd "$archive" && shasum -a 256 -c "$here/archive.sha256")
    python3 -B "$here/vectors.py" "$archive" "$out"
    (cd "$out" && shasum -a 256 -c "$here/vectors.sha256")

Uniform2754ChainRepairGapVectors defines the 29 lists xs{q}B{B}
in AnyCut.Forest.Fold. Each has q+1 entries in increasing index order.
The vectors alone make no claim about the recurrence.

## Terminal sheets

    python3 -B "$here/terminal.py" "$archive" "$out"
    (cd "$out" && shasum -a 256 -c "$here/terminal.sha256")

Use the existing project dependencies including the generated catalogue and
layout bins. Compile the following modules in order with the common prefix
`Uniform2754ChainRepairRound`. The first four are in src. The others are
generated into the output directory.

    Core Fast Sheets Link
    Terminal Back0 Back1 Back2 Back3 Back4 Next End Upper

Run one Lean process at a time with `-j1 -M 7500` and the output oleans
on LEAN_PATH. The eight diagonal intervals in each terminal sheet are checked
separately with `decide +kernel`. The visit and layout constants are regenerated
from the grid and layout recurrence. The Link module imports PairInt, so its
proofs connect the lightweight recurrence to the original by induction on the maximum and reduction of the remaining definitions.

`Coins.Rounded.upper40` proves `Coins.Integers.upper40 fee40 77` and
`Coins.Rounded.upper36` proves `Coins.Integers.upper36 fee40 fee36 77`
in the AnyCut namespace. These are the five B40 sheets and the B36 sheet.
