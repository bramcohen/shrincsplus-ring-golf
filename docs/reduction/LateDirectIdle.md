# Zero incoming rows in block one

## Approach

For each of the three widths, block one begins after slot zero.
An incoming true flag requires that slot. Its reserve is zero,
independently of the output, so prove the associated table tests
once for arbitrary table contents.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_idle.py`.
The [check](scripts/late_direct_idle.py) finds no such rows in
either exact bank. Per width the full prefix through degree ten
would check 9,724 vacuous inequalities. The pooled checks through
degree 28 would add 17,110. This counts both output flags and,
for the prefix, both tag classes.

## Proof

For a family from 1 to 3, substitute block one into the starting
slot. Each possible width gives a positive start. In the pooled
evaluation the first fee then vanishes. The tariff and price
return zero, hence so does the signed sum by induction on its list.
Extracting any digit from zero yields zero. In the detailed evaluation
the same reserve multiplies the point value. Sums of these points
on each axis vanish, as do all remaining products and signed sums.
The resulting inequality holds for any natural table entry.
Induct over the digit checks, then the column checks.
