# Guard separation without a suffix table

Consider a retained ordinary X tip at date 44 or 45 from t=day−i−2.
Write L=2^i, 0≤i≤7, b for the direction at t, and 0≤x≤L for
the coordinate. In signed lifts the tip is

    4L P_t + 3(1−b)L + 1024 + x   modulo 2049.

At 44 the target is 4L P_t+2Lb+z with 0≤z<2L. The tip displacement
is 1024+3(1−b)L+x−2Lb−z. For b=1 it lies between 1025−4L
and 1024−L, and for b=0 between 1025+L and 1024+4L. The only
possible problematic extrema are 513 and 1536 when L=128.
Excluding the two age-seven endpoints removes both. Thus the
displacement belongs to [514,1023] or [1026,1535], disjoint from
zero, the six guard shifts and a newly diverged center. The O
displacements ±1023 are also in this union. For a first marker tied
at 44, j=35 and i=8. In the oriented view subtract [256,511] from
1024+[1,255] to get [514,1023]. Negation modulo 2049 swaps the
two intervals, so the same separation follows in either orientation.

At 45 subtract twice the target at 44. The target at 44 is
2L P_t+Lb+z with 0≤z<L. Thus the difference is

    1024+3(1−b)L+x−4Lb−2z.

For b=1 it lies in [258,1021], for b=0 in [1028,1536]. At L=1
the latter uses x=1, the retained far endpoint. Twice any member
of {0,±1,±512,±513,±1023,±1024} plus a bit misses both intervals
modulo 2049. Hence neither a tested helper nor a fresh exit nor
an O request can be the parent of the tip.

In a realized row each tested helper is a center or has one of the
six offsets by alignment of the ordered guard injection. Consequently
every label on a date-45 tip is untested. Its true last bit equals
the auxiliary bit by the fibre definition. Together with equality of
the core through 44 this gives equality of the tape site at 45, which
is the only extra position needed in the recording proof.
