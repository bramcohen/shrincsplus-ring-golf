"""Check small steps and remaining budgets for the joint invariant."""


def check():
    count = 0
    for b in range(12):
        for o in range(12):
            for d in range(b+1):
                for e in range(o+1):
                    for steps in range(d+e+1):
                        assert steps + (b-d) + (o-e) <= b+o
                        count += 1
    print(count, "budget splits")


if __name__ == "__main__":
    check()
