# Packing the fresh count with the terminal degree

## Approach

The [degree lanes](LateDirectTerminalReuse.md) compute several
selection degrees together. In the pooled table the states still
have two count arguments, joins and fresh. Keep joins explicit and
encode fresh in the digit position along with the selection degree.
The resulting table can use the same level bounds and answers as
the [integer check](LateDirectLevelScale.md).

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_double_lanes.py`.
The [script](scripts/late_direct_double_lanes.py) checks every pooled
entry at loads 20 and 28 on dates 32, 35, 40 and 43. The comparison
covers 2,664 answers. On date 32 the number of cached function
arguments falls from 53,130 to 10,626 at load 20 and from 237,336
to 35,960 at load 28. The sum of bit lengths over nonempty suffix
results is 1,092,563,470 and 6,369,763,434 bits respectively.
These integers are larger. A kernel timing and peak memory check
are needed before selecting this method.

## Math for the proof

Let B = n+1, w = 224+13n and R = 2^w. At joins count a place
the level for selection degree d and fresh count r at digit Bd+r,
using zero for degrees outside the date set or a+d+r > n.
Write V(a) for the encoded value of a suffix. For a new tick the
recurrence is

    idle V(a) + fresh floor(V(a)/R) + joins V(a+1)
      + select floor(V(a)/R^B).

At suffix length m, every digit is strictly below 2^(224+13m).
The seed satisfies this by the level check. Each exact shift keeps
that bound on the remaining digits, and the four weights sum to
at most 8192. The result thus fits in w bits at every step, with
no carry between digits.

Induct on the suffix length for arguments satisfying a+r+d+m ≤ n.
For m > 0, the fresh shift reads Bd+(r+1) with r+1 < B. The
selection shift reads B(d+1)+r. The join term increases a in the
other argument. Each satisfies the required inequality at m−1.
This proves that the digit at Bd+r agrees with the ordinary sum
of selection degrees shifted by d and fresh index shifted by r.
For a list of length n take a = d = r = 0 and read the lowest
digit. Extraneous digits near the end of a band cannot reach a
requested argument.
