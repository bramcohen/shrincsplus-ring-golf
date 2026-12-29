"""Check two successive product extensions on unequal local completions."""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def check():
    # Each of two outer states has mass 1/2, then a uniform local draw.
    old = (("a", "b"), ("a", "c", "c"))
    expected = {"a": Fraction(5, 12), "b": Fraction(1, 4), "c": Fraction(1, 3)}
    selectors = {"a": (1, 1, 2), "b": (0, 1), "c": (0,), "absent": (1,)}
    active = {"a", "c", "absent"}
    draws = {("a", 1): (3, 4), ("a", 2): (5, 5, 6), ("c", 0): (7,),
             ("b", None): (8, 9), ("absent", 1): (10,), ("a", 0): (11,)}
    before = defaultdict(Fraction)
    after = defaultdict(Fraction)
    count = 0
    for state in old:
        for leaf in state:
            for sel in product(*selectors.values()):
                tag = (leaf, dict(zip(selectors, sel))[leaf] if leaf in active else None)
                for row in product(*draws.values()):
                    mass = Fraction(1, len(old) * len(state) * 6 * 12)
                    before[leaf] += mass
                    after[tag, dict(zip(draws, row))[tag]] += mass
                    count += 1
    assert before == expected
    assert sum(after.values()) == 1
    for tag, outcomes in draws.items():
        leaf, selector = tag
        weights = selectors[leaf] if leaf in active else (None,)
        p = expected.get(leaf, 0) * Fraction(weights.count(selector), len(weights))
        for outcome in set(outcomes):
            assert after[tag, outcome] == p * Fraction(outcomes.count(outcome), len(outcomes))
    print(f"{count} completions checked, both marginal identities hold")


if __name__ == "__main__":
    check()
