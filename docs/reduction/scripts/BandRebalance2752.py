"""Conditional balance at two trial tick totals including spill, in micro-G."""

from fractions import Fraction as Q

scale = 2**20
unit = 10**9
room = Q("4711.5") - 1144
warm = Q("958.914184783")
terminal = Q("103.713903664")
prefix = Q("104.048")
fold = Q("2135.5")
assert room - fold == 1432
assert warm + terminal == Q("1062.628088447")
assert fold * scale == 2239234048


def check(name, ticks, budget, direct, delta, left, gap):
    joint = Q(ticks, scale)
    maximum = room - joint
    # For a decimal F cap keep the largest whole billionth that fits.
    F = Q(int(maximum * unit), unit)
    assert F == Q(budget) and F <= maximum < F + Q(1, unit)
    assert F - terminal == Q(direct)
    assert F - terminal - warm == Q(delta)
    assert Q(delta) - prefix == Q(left)
    assert fold * scale - ticks == gap
    assert (joint <= fold) == (gap >= 0)
    print(name, "J", joint, "max F", maximum, "max delta", maximum - warm - terminal)
    print("safe F", budget, "delta", delta, "after prefix", left, "Fold tick margin", gap)


check("strict", 2225996378, "1444.624425888", "1340.910522224",
      "381.996337441", "277.948337441", 13237670)
check("packed", 2278702757, "1394.359705924", "1290.645802260",
      "331.731617477", "227.683617477", -39468709)
check("Fold cap", 2239234048, "1432", "1328.286096336",
      "369.371911553", "265.323911553", 0)
assert Q("2173.140") * scale < 2278702757 < Q("2173.141") * scale
