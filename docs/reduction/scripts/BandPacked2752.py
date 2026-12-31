"""Check rounded caps at the packed hM1 interface by rational arithmetic."""
from fractions import Fraction as Q

F = Q(1394359705924, 10**9)
J = Q(2173140295, 10**6)
L = 1144
limit = Q(47115, 10)
tick = 2**20
N = 2278702757
assert N < J*tick < N+1
assert J*tick - N == Q("0.96992")
assert F + J + L - limit == Q(924, 10**9)
assert limit - (F + Q(N, tick) + L) == Q(2023, 2048000000000)
safe = Q(1394359705, 10**6)
assert safe + J + L == limit
assert safe - Q("1062.628088447") == Q("331.731616553")

lo = F + Q(123, 1000) + J + L + Q(9199, 1000)
assert lo == Q(4720822000924, 10**9)
low = Q(5713, 4379) * Q(2786815191, 10**6) + Q(5713, 4002) * lo
assert low == Q(54048162461003057, 5209500000000)
assert 10375 - low == Q(400038996943, 5209500000000) > Q("0.07679")
print("balance excess", F + J + L - limit, "low charge margin", 10375-low)
