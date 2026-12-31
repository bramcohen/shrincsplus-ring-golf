# Aggregate price with the seven-cutoff Walk panels

Use [WalkFrontPools](WalkFrontPools2752.md) with cutoff 7 and mode
0 on the rank threshold 6, shift 5, hot cap 1 evaluator. Keep all
widths separate through their final ceilings. This is a joint
replay of these choices. No age cap, clipped price or width charge
is included.

## Budget check

For each q from 6 through 28 and each width let Z be the integer
upper m · 2^e from that evaluator. Assign the ceiling of
width_price(q,u,(m,e)) to B(q−1,i). Its unit is one billionth of
a μG. The individual ceiling comparison is checked by multiplying
through by the denominator in Uniform2754WorkerThreeWalkBill2752.py.
Given the upper comparison to FixedUnit.total of the panel argument,
monotonicity and division with remainder give the second family of
[RetainSharedBudget](RetainSharedBudget2752.md). The report adds
these three ceilings per load.

The sum of all 69 charges is 114388820784, compared with
113464697411 installed. The combined increment is **0.924123373 μG**.
The three earlier loads add 1382519568. With the D of
[DirectOpenSweep](DirectOpenSweep2752.md) the third comparison is

    1000 · 1016601808 + 114388820784 + 1382519568
      = 1132373148352 ≤ 1136000000000.

This leaves **3.626851648 μG** before the unchanged correction.
The criterion uses the joint allocation. It gives no proof of the
old individual firstLimit checks. Do not add the combined increment
to either constituent price.

## Reproduction

Use the scripts tree from 16e20263b66ee82e459e610b0eb725df6083e9d2
as in WalkFrontPools. For each q in increasing order run

    python3 -I -B docs/reduction/scripts/WalkFrontPools2752.py "$tree/docs/reduction/scripts" "$q" 7,0

The SHA256 of the 23 result lines beginning with a decimal load,
including LF, is
`a104fa5ddb04bbb6897820bc3b3bbf51651e55f69cd95480f47fa6440f4b080e`.
The 23 two-integer panel counts on standard error have SHA256
`e3fb7e4fabf12e97e69c8f21be10c0643ce7553f566ad76986390d33a82a2c2d`.
There were 12076 groups and 4956 pooled groups in the replay.
The larger counts of [WalkPanelCounts](WalkPanelCounts2752.md)
are structural estimates before removing zeros.

The run reused a compiled evaluator and cached input data. The
degree rows are read by degree, paid count and late count. A larger
maximum degree only changes the packing base and extends the loops,
leaving those signed coefficients unchanged by the half-base bound.
Restrict rank and moment tables to the requested triangle. Tables
of selected targets and terms retain all their function arguments.
For the menu action with multiplicity m, write P for push with all
parameters fixed. It is linear in the input coefficients, since its
fresh test uses the index, and so

    ∑_{m=0}^M split(m) P^m R_m

can be evaluated from M downward by adding split(m) R_m after
each application of P to the accumulated tail. In exact truncated
products encode (n,i,h) by 1024n+32i+h. Each secondary index is
bounded by n by induction through push and product. For retained
pairs the sum of total degrees is at most 28, so neither secondary
index carries. Integer multiply-add at the resulting index is the
same convolution. These shortcuts concern input generation only.

## Decision

Keep this as a priced scenario. The fee-site reduction from
78347969 to 34013714 is worth 443.34255 seconds at two passes
of 5 μs per site. Even 34013714 sites omit other work. The
dense broad-rank model alone after the substitution uses
186484 · 108 · 60 μs = 1208.41632 seconds, above the 1100
second G4.2 budget before adding any terminal work. No time
credit is booked against a measured run. The rejected
WalkCombinedAge option remains separate.
