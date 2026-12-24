"""Exact comparison budgets for WorkerThreeThreshold, Python 3.11+.

These are sufficient and necessary thresholds for the paper reductions,
not measurements of an installed program. No floating point arithmetic.
"""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O")

H = 2**127
unit = F(1, H)
floor = F(1, 2**128)
c = F(2**59 + 131, 131 * 2**179)
bias = 1 + F(1, 2**80)
bad = F(1, 2**160)
fixed = F(1, 2**132)
per_action = 17 * floor**2 + F(4, 2**272)
tier = 1 + F(5, 2**24)
allow = 1 + F(1, 2**106)
alpha = sum(
    F(1, d)
    for d in (
        38392616748860268407734417364316382778044350607805303,
        2399387541375969957,
        12364470614,
        41698711,
    )
)
assert alpha == F(
    1142841012847415678654178004768426375340788231271722793819633422784165926963513615,
    47494822614154711733237666538606352315884010459159615704532141343985486052630763800049934,
)

# Short2755, Windows93, Outer, Rates, Close and RootFundCore.
z1 = 5 * 960 + 6 * (992 - 960)
z3 = 5 * 312 + 6 * (412 - 312)
z = 2**18 * z1 * z3
npos2 = 2**18 * (992 - 960) * (412 - 312)
ld = 2**40 + 2**31 + 2**20
zm = z - (36 * 614407 + 512 * 36 * 82 + 512 * z1 * 6 * 2)
assert zm > 0
hb = npos2 * 128 * F(ld * 36, zm * 1024) ** 8 + F(1, 2**19)
half = c * (hb / 2 + F(1, 2**40)) + F(1, 2**24) * F(3, 2) * c


def loaded(n, p):
    return allow * (
        bias
        * (tier * p + 2 * bad + bad + n * half + F(1, 2**366) + F(33, 10 * 2**130))
        + floor
    )


slope = allow * bias * tier
# allowanceAt n divided by n*unit for n >= 100 is slope_rate - intercept/n.
slope_rate = (unit - allow * bias * half) / (slope * unit)
intercept = loaded(0, 0) / (slope * unit)


def allowance(n):
    if n < 100:
        return n * unit * F(99, 100)
    ans = (n * unit - loaded(n, 0)) / slope
    assert loaded(n, ans) == n * unit
    assert ans / (n * unit) == slope_rate - intercept / n
    return ans


def necessary(n):
    return (1 + 2 * alpha) * allowance(n) + n * per_action


def direct(n):
    ans = ((n + 2) * unit - fixed) / bias - bad
    assert fixed + bias * (ans + bad) == (n + 2) * unit
    return ans


def stopped(n, terms=48):
    """Bracket n*f + 1 - (1-(c-f))**n, without expanding an enormous power."""
    assert 1 <= n <= H and terms > 0 and terms % 2 == 0
    x = c - floor
    assert 0 < n * x < F(1, 2)
    a = n * floor
    term = F(1)
    for k in range(1, terms + 1):
        term *= F(max(0, n + 1 - k), k) * x
        a += term if k % 2 else -term
    tail = term * F(max(0, n - terms), terms + 1) * x
    if n <= 256:
        assert a <= n * floor + 1 - (1 - x) ** n <= a + tail
    assert tail / (n * unit) < F(1, 2**240)
    return a, a + tail


def dyadic_power(r, n):
    """Outward-rounded repeated squaring for a second check of the powers."""
    scale = 1 << 448
    a, b = scale, scale
    lo, hi = int(scale * r), -((-scale * r) // 1)
    while n:
        if n & 1:
            a, b = a * lo // scale, -((-b * hi) // scale)
        lo, hi = lo * lo // scale, -((-hi * hi) // scale)
        n //= 2
    return F(a, scale), F(b, scale)


def cross_check():
    points = {2**j + offset for j in range(128) for offset in (-1, 0, 1)}
    points.update((99, 100, 101))
    points = {n for n in points if 1 <= n <= H}
    for n in sorted(points):
        x, y = stopped(n)
        lo, hi = dyadic_power(1 - (c - floor), n)
        a, b = n * floor + 1 - hi, n * floor + 1 - lo
        assert 0 <= b - a < n * unit * F(1, 2**300)
        assert max(a, x) <= min(b, y)
        assert direct(n) > necessary(n) > b
    print("independent power checks", len(points))


def down(v, digits=6):
    units = 10**digits
    t = v * units
    k = t.numerator // t.denominator
    return f"{k//units}.{k%units:0{digits}d}"


def up(v, digits=6):
    units = 10**digits
    t = v * units
    k = -((-t.numerator) // t.denominator)
    return f"{k//units}.{k%units:0{digits}d}"


def global_bounds():
    # The normalized rate is constant on 1..99, then increases to slope_rate
    # in the infinite limit. The stopped normalized rate decreases.
    assert 0 < floor < c < unit and 0 < intercept
    assert F(99, 100) < slope_rate - intercept / 100 < slope_rate < 1
    assert c / unit < F(99, 100)
    min_stopped = stopped(H)[0]
    assert (1 - bad) * min_stopped > F(879419058130, 10**12)
    high = (1 + 2 * alpha) * slope_rate + per_action / unit
    assert high < F(999933548456, 10**12)
    fixed_margin = F(63, 32) / bias - bad / unit
    margin = 1 / bias - high
    assert margin > F(66451544, 10**12)
    assert fixed_margin > F(19687499998, 10**10)
    weak_room = ((1 / bias - per_action / unit) / slope_rate - 1) / 2
    assert weak_room > F(33252044, 10**12)
    assert weak_room / alpha > 1381
    for w in (0, alpha, F(33252044, 10**12)):
        sampled = (1 + 2 * w) * slope_rate + per_action / unit
        assert bias * sampled < 1
        if w <= alpha:
            # At or below alpha the sampled comparison keeps both terms of (1).
            assert 1 / bias - sampled >= margin
            assert fixed_margin > F(19687499998, 10**10)
    assert F(17, 2**256) + F(1, 2**272) < per_action
    # Positivity of the stronger direct margin over the necessary upper
    # limit holds for all n by the preceding two coefficient inequalities.
    print("non-strong upper in millionths", up(10**6 * alpha))
    print("half131 per unit in millionths", up(10**6 * half / unit))
    print("asymptotic rate upper in millionths", up(10**6 * slope_rate))
    print(
        "direct headroom lower per unit in millionths",
        down(10**6 * (1 / bias - high)),
    )
    print(
        "direct fixed headroom lower in units", down(F(63, 32) / bias - bad / unit, 10)
    )
    print("sampled weak mass allowed in millionths", down(10**6 * weak_room))
    print("multiple of non-strong bound", down(weak_room / alpha, 4))


def show(label, n):
    a, b = stopped(n)
    v = (1 - bad) * a + n * per_action
    low = n * floor * (1 - bad) + n * per_action
    u = necessary(n)
    d = direct(n)
    assert 0 < low < v <= b + n * per_action <= u < d
    assert d - u > (F(19687499998, 10**10) + n * F(66451544, 10**12)) * unit
    assert (1 + 2 * F(33252044, 10**12)) * allowance(n) + n * per_action < d
    m = F(10**6, 1) / (n * unit)
    # Certify the last displayed digit of the lower bound.
    assert down(m * v) == down(m * ((1 - bad) * b + n * per_action))
    # Compute the difference on rationals, before rounding either endpoint.
    printed_gap = F(down(m * (d - u)))
    rounded_endpoints = F(down(m * d)) - F(up(m * u))
    extra = printed_gap - rounded_endpoints
    assert extra in (0, F(1, 10**6))
    print(label, down(m * v), up(m * u), down(m * d), down(m * (d - u)))
    return bool(extra)


if __name__ == "__main__":
    global_bounds()
    cross_check()
    print("n line_floor_down necessary_up direct_down difference_down")
    differences = []
    for label, n in (
        ("1", 1),
        ("99", 99),
        ("100", 100),
        ("2^40", 2**40),
        ("2^90", 2**90),
        ("2^126", H // 2),
        ("2^127", H),
    ):
        if show(label, n):
            differences.append(label)
    assert differences == ["100", "2^40", "2^90", "2^126", "2^127"]
