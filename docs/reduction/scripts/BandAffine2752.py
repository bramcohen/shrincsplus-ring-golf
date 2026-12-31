"""Conditional hM1 arithmetic for the affine strict and packed trials."""
from fractions import Fraction as Q

scale = 2**20
limit = Q(47115, 10)
late = 1144
warm = Q("958.914184783")
terminal = Q("103.713903664")
installed = Q("1072.498194")
difference = Q("154.315223")


def check(joint, cap, allowed, slack):
    room = limit - late - joint
    assert room - cap == slack >= 0
    assert cap - terminal - warm == Q(allowed)
    assert installed + terminal <= Q("1176.213") <= cap
    assert warm + difference + terminal == Q("1216.943311447") <= cap
    print("J", joint, "F ceiling", room, "delta allowed", allowed, "slack", slack)


N = 2224525675
J = Q(N, scale)
F = Q(1446026997566, 10**9)
assert J == Q("2121.47300243377685546875") < Q("2121.473003")
assert limit - late - J == Q("1446.02699756622314453125")
assert F - terminal == Q("1342.313093902")
assert F - Q("1176.213") == Q("269.813997566")
assert Q("2135.5") * scale - N == 14708373
check(J, F, "383.398909119", Q(457, 2048000000000))

packed = Q(2278702757, scale)
rounded = Q("2173.140295")
assert packed < rounded
check(packed, Q("1394.359705924"), "331.731617477", Q(2023, 2048000000000))
check(rounded, Q("1394.359705"), "331.731616553", Q(0))
