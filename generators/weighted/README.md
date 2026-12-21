# Weighted row certificates

Run from the public repository root on macOS with Python 3 and clang++.

    python3 -B generators/weighted/generate.py src

The destination may instead be an empty build directory. The generator
verifies every file against SHA256SUMS before writing any output. It
refuses to overwrite a different file. Generated modules import
Uniform2754LateWeightedInitial and can be checked independently.
Use the same compiler and math library as the reference build (Apple
silicon, Apple clang++ with -O3). Platform differences in floating-point
rounding can cause a checksum failure.

The four rows of rates.txt are bank prices in units of 1/65536, ordered
by bank, number of tickets, then run length. Each line of factors.txt
gives j, k, n and the numerators of the three factors with denominator
4096. Rows 1 to 590 cover endpoints and 591 to 1037 cover CH38. The
geometric tail starts at five. The C++ search proposes dyadic witnesses.
Python evaluates the initial ceiling using exact fractions. Lean checks
the date inequalities and ceiling in the kernel.

## Projected bills

After generating the rows, run in the same repository root and use the
same destination directory.

    python3 -B generators/weighted/bills.py src

The script checks the input rows against SHA256SUMS and the generated
modules against BILLS.sha256. Each module imports one weighted row and
Uniform2754LateWeightedBilling. The theorems are named paid followed by
the size for endpoint cells and paid for late rows, in the corresponding
Fast.R... namespace. The conclusions are Billing.high and Billing.late.

The fields of charges.txt are date, width index, lane count, numerator
and denominator of a proposed common multiplier in ticks, then one or
more size,ticks pairs. Size zero denotes a combined late bill. The
multiplier includes the unit cap and the leaf factor. The generator
multiplies it by the exact row ceiling and divides by the tick allocation
and common coefficient denominator. The Lean proofs check the resulting
ratio against both the actual weight and the profile grid. No correctness
assumption about the proposed multiplier is needed.

## Collecting the inequalities

    python3 -B generators/weighted/collect.py src

The 67 modules in COLLECT.sha256 include blocks of at most 60 cells,
two aggregate lists, the late tick table, and its coverage theorem.
The generator uses charges.txt. Build Uniform2754LateWeightedHighAll
and Uniform2754LateWeightedLateCoverage after the billing proofs.

In the Weighted.Billing namespace, checkedHigh proves every entry of
cellsHigh. Each entry has the width index, load, date, size (3 to 11),
and ticks. The theorem checkedHigh.high_cell gives the review bound
from membership. The theorem proj_fits applies the 447 late bills to
a budget whose projected part covers ticks on the required rows.

For the endpoint assembly, import Uniform2754LateWeightedLinkHigh
and Uniform2754LateWeightedHighAll. Use projected cellsHigh as the
selector. It tests membership with the actual EndTable.endTicks, so the
tick table must include the weighted allocations for those cells to
be selected. The Checked.endpoint theorem combines the checked list
with ProjectedSound, OrderedSound and the ordered branch tick bound.
The load limit follows from the first conjunct of projected, and
exact_moment supplies the equality for the census comparison.
