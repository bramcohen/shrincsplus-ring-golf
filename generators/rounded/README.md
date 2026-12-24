# Rounded gap archive

Use the 42-bit upper rounding from [the gap replay](../../docs/archive/Uniform2754ChainDirectFixGap.md).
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

## Date twelve

    python3 -B "$here/datetwelve.py" "$out"
    (cd "$out" && shasum -a 256 -c "$here/datetwelve.sha256")

This needs no archive. It writes `Uniform2754ChainRepairRoundDateTwelve`, which
imports the generated Upper module and `Uniform2754OrderedDateTwelveUpper` from src.
Compile it after Upper. `Uniform2754.OrderedAssign.dateTwelve : DateTwelveBound table8`
depends on the standard axioms and checks in about 5 CPU s.

The same command also writes `Uniform2754ChainRepairRoundDateTwelveSharp`.
Compile it after Upper and `Uniform2754OrderedDateTwelveAt`. Its theorem
`Uniform2754.OrderedAssign.dateTwelveSharp` checks the stronger bound
`286 / 10^10` on the same sheet. This leaves room for the path count
factor in `Uniform2754OrderedPinCap`.

Finally, compile the generated `Uniform2754ChainRepairRoundLastEight`
after Sharp and `Uniform2754OrderedPinPhysical`. It supplies
`certifiedTerminal : OneTerminal` and `certifiedEight : LastEight`
in `Uniform2754.PriceBridge.OrderedReserve`.

## Regular stages

    python3 -B "$here/regular.py" "$archive" "$out"
    (cd "$out" && shasum -a 256 -c "$here/regular.sha256")

With the same prefix, compile Regular, DP, Tensor, Bill and Join from src.
Then compile the generated modules in the following order. Replace Q by each
of 29 through 36, 40, 46, 52, 60, 68 and 77.

    DataQB32 ProofQB32 CheckQB32
    DataQB28 ProofQB28 CheckQB28

For a partial run, pass a space-separated list of tiers after the output
directory. The checksum file lists all 84 modules. CheckQB32 uses the B36
terminal sheet and CheckQB28 uses the B32 sheet at that same Q.

Each Proof module checks every coefficient of the transfer recurrence
against a packed witness. DP proves the recurrence using remaining counts
agrees with the accumulated-count definition. Tensor checks individual
masks up to width eight, a maximum per width through fifteen and one
pooled maximum thereafter. Bill propagates these upper bounds through
the nonnegative sums. Each Check module verifies the sheet in blocks
of up to six diagonals. Join proves the resulting inequalities transfer
to the original integer recurrence once the four demands are identified.

## Projection certificates

After generating the vectors and both sets of sheets, run

    python3 -B "$here/projections.py" "$out"
    (cd "$out" && shasum -a 256 -c "$here/projections.sha256")

Compile Uniform2754ChainRepairRoundAlloc, Uniform2754ChainRepairRoundGoals
and Uniform2754ChainRepairGapProjections in that order. The last module
also imports the existing Uniform2754ChainRepairFourScope.

RoundAlloc checks the binomial sums against the exact vector entries.
RoundGoals proves the integer demands from the input match the project's
demand function at each cap. GapProjections exports the following names
in AnyCut.Forest.Fold, with Q and B replaced by decimal numerals.

* `roundedQ` and `goodQ` give the archive and the proof of
  `Coins.Integers.Good Q (OrbitLimits.cap Q) roundedQ`.
* `projected{Q}B{B} {n : ℕ} (h : n ≤ Q)` proves
  `Plan.Projected n B (fun i => xs{Q}B{B}.getD i 0)`.
  For example, `projected29B28` uses `xs29B28`. All fourteen tiers
  have B28 and B32, and tier 77 additionally has B36.

The generator emits 97 Lean modules in total across the four scripts.
Only the generators and their SHA-256 manifests are tracked.
