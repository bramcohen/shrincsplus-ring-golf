"""Exact allowance checks for the conditional retained and band bounds."""
from fractions import Fraction as Q

warm = Q(931674851055 + 27239333728, 10**9)
terminal = Q(103713903664, 10**9)
retained = warm + terminal
assert retained == Q(1062628088447, 10**9)
ticks = 2526828315 + 3752528
assert ticks == 2530580843
joint = Q(ticks, 2**20)
cap = Q(47115, 10)
late = 1144
F, J = Q(106402, 100), Q(25033, 10)
assert retained <= F and F + J + late <= cap
assert joint < Q(241335, 100)
assert Q(115415, 100) + Q(241335, 100) + late == cap
assert cap - retained - joint - late > Q(91521, 1000)
factor = Q(1037, 1000)
assert factor * joint < J
extra = int(J * 2**20) - ticks
assert ticks + extra <= J * 2**20 < ticks + extra + 1
print("unscaled ticks", ticks, "additional whole ticks available", extra)
print("scaled joint", factor * joint, "margin under band cap", J - factor * joint)
