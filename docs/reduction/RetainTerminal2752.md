# Terminal contraction at 2,752

Separate the three age lanes from the outer sum. The lane function
takes d, the advanced window, s, the integer mask and the due count.
It receives no incoming or first-position flag. This allows a common
lane calculation across both flags whenever the due count agrees.

Read each of the (q+1)^2 digits of the refined block-seven incoming
word. If k+x+E+L exceeds q, discard the digit. Otherwise multiply
it by 4096^(q-(E+L)) and 23120^(q-(k+E+L)). A nonzero digit visits
the four positions and their selected masks. The [mask computation](RetainMaskWeight2752.md)
examines at most 64 position-mask pairs per s, plus the cheap test
for membership. The first-position tariff additionally requires a
positive due count.

The packed incoming identity identifies the digit with rowWeight's
unpacking. The step only changes k, adding E then L. The earlier
weight and count identities turn each integer-mask payment into its
finite-set form. Apply the terminal sum identity and then the
[Setup budget](RetainPlan2752.md) to replace the two terminal prices
in the score at once.
