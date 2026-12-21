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
