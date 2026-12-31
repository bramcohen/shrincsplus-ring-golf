# Independent area schedules on the two sides

Use the same three spacing choices and A60 caps as
[AreaMerge](AreaMerge2752.md). A left table can share its bank
with a right table of equal width even if the selected anchors
differ. The row computations have different gaps. In particular
the gain from eliminating a left sweep must use only its left
rows and reads.

## Proof interface

In Uniform2754IncompleteAreaBlockGenerated take the theorem
areaBlockGenerated with lo,len replaced by loL,lenL,loR,lenR of
type ℕ → ℕ. Keep every other parameter. Duplicate blk for those
two pairs. In left use lenL and loL, in right use lenR and loR.
In bill the left factor uses loL and the right uses loR.
The conclusion stays exactly the same.

For each y in the integer interval apply the first coverage
hypothesis at y.toNat and the second at 2048−y.toNat−L.
Use the first pair in lp, lcap and l, the second in rp, rcap
and rt. The respective blockPrices calls give the two pointwise
bounds on the original fees. forwardBill on each side then bounds
the unscaled side by that side's fwdOut divided by scale. The
mirroredReplay identity in the original proof concerns the
original fee and needs no equality between blocks. Multiply
the bounds using nonnegativity, sum, and apply scaledBill with
the same positive scale. This proves the new theorem. The
original follows by specializing both pairs to the same functions.

Apply AreaAnchor and AreaScalarCheck separately for each side.
For side b and group i use spacing u selected at index 2i+b,
anchor floor(y/u)*u and length L+u−1. The group width W=2d
is divisible by u, so the anchor always identifies the group
within that side. Use the matching side of the uniform sweep.
The static checks depend on width and lane, so retain three
sets of static checks per lane as in AM.

## A path with separate choices

Write n=2049−L=(k−1)W+r with 1≤r≤W. For y=iW+t the reflected
stop n−1−y belongs to right group k−1−i if t<r and k−2−i
otherwise. Consequently in the order

    right k−1, left 0, right k−2, left 1, …, right 0, left k−1

the left group is at position 2i+1 and the right group at
2i or 2i+2. Each product joins adjacent positions, including
when r=W and half the possible edges are empty. Charge the
product at the later endpoint. For each side use its own
prefix cost, summing 2·(10+3·reads) over rows with gap L−1
or L respectively. Removed and added cuts have exactly those
prefix costs. Use the three-state recurrence of AreaMerge with
the resulting edge bills and vertex gains. A prefix ending at
a given choice needs no other state since only the next edge
can still use the choice. The slope search selects witnesses
without claiming optimality under a bill constraint. Recompute
the entire dot and gain from the selected codes.

## Reproduction and census

Run python3 -I -B docs/reduction/scripts/AreaSides2752.py with
the same executable as AreaMerge. Run AreaSidesChoice2752.py
under the same interpreter with the stdout paths of AreaSides
and AreaMerge in that order. The two new output digests are

    d648d604ea697fa6c8224f50e3fc91e8f46449f55d1e65d0a9ce4548508f7fca
    c16d73189e81633534814289703b21414667c95d240dc6302ee97b787989fb85

The selector verifies all 60 lane caps and takes the better
feasible saving in each lane. In 12 lanes the old shared search
did better. Duplicate each of its codes in the new witness by
writing the nibble 5 times the two-bit code. Thus both sides
choose the same spacing and the original bill and saving apply.

Gross savings under A60 rates are 267.784814 s at lengths 7–8,
245.382770 at 9–16 and 451.996658 at 17–36. Retain the AM
debit of 4 CPU s per lane for static checks. At twice the debit
the full saving falls to 485.164242 s. The 6884 literal and
delimiter bytes fit within 8000 B. Allow 12000 B for lookup,
14000 B for coverage and 6000 B for the theorem generalization.
The full improvement over AM is only 51.227472 CPU s. Use at
most one schedule per lane. The short version can accompany AN
choices leaving those lanes unchanged. Arithmetic is stage 4.
Lean checking and resource measurements remain open.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.LR | 2 | astra-w17 | AreaSides2752 after A60 instead of AM | 0 | +40000 | −725.164242 |
| 11.6.5 W17.LR4 | 2 | astra-w17 | AreaSides2752 short only instead of AM4 | 0 | +40000 | −251.784814 |
