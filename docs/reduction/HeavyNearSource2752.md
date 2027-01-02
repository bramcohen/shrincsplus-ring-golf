# Position and turn of the selected near helper

For a nonempty near tag let m be the near arc's age and d=m+1.
Use the frame of the sibling at j+1. At age zero the target has
oriented coordinate 1, including when the order of the siblings is
reversed across the wrap. If the first m reflected turns after j
are zero, induction with FrameOf.stepSite puts the target at 2^m
at date t=j+1+m. The zero-prefix condition for d also says that
the oriented target bit there is zero. A passing near marker is
by definition at oriented coordinate 1024+2^m.

In the unreversed frame this puts its helper at target + 1024
modulo 2049 and the target bit is zero. In the reversed frame
the displacement is minus 1024, congruent to 1025, and the target
bit is one. The sites are distinct in both cases. Doubling shows
that the helper arrives precisely on choosing the opposite bit.
On choosing the same bit the displacement one step later is minus
one for target zero and plus one for target one, giving the claimed
immediate exit.

The injection in a public marker term provides the name by the
index of the near arc. At a positive term the index exists by the
tag definition and is unique by near_unique and strict increase.
The date and both tested bits are fixed by the stored cores for
j<36 and m<6. Thus the arrival versus immediate-exit choice is fixed
for every residual witness of that term. On the arrival branch the
singleton at the block and turn of t is a valid forced set. Else
all forced sets are empty. This supplies the physical input of
HeavyNearBit, including the distinction from all ordinary arrivals.
