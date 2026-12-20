"""Check the outer and optional inner decisions with disjoint central labels."""
from itertools import product


def check():
    count = 0
    for tags in product(range(3), repeat=4):
        outer = {i for i, t in enumerate(tags) if t == 1}
        inner = {i for i, t in enumerate(tags) if t == 2}
        for need, good, first, more in product((False, True), repeat=4):
            if not need:
                choices = [set()]
            elif not outer:
                choices = [set(range(4))]
            else:
                choices = []
                for a in outer:
                    if good and first and more:
                        if inner:
                            choices.extend([{a, b} for b in inner-{a}])
                        else:
                            choices.append({a} | (set(range(4))-{a}))
                    else:
                        choices.append({a})
            assert choices
            if outer and inner and need and good and first and more:
                assert all(len(s) == 2 for s in choices)
            count += 1
    print(count, "central and inventory cases")


if __name__ == "__main__":
    check()
