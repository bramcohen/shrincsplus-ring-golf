"""Compare the recursive mask with the forward order of the failed slots."""
from itertools import product


def check():
    count = 0
    for mask in range(16):
        failed = [i for i in range(4) if mask >> i & 1]
        for a in range(6):
            for uses in product(range(3), repeat=len(failed)):
                seen = []
                def visit(slots):
                    if not slots:
                        return 0
                    j = visit(slots[1:])
                    seen.append((slots[0]+1, a+j))
                    return j + uses[failed.index(slots[0])]
                assert visit(failed[::-1]) == sum(uses)
                assert seen == [(i+1, a+sum(uses[:r])) for r, i in enumerate(failed)]
                count += 1
    print(count, "mask loads")


if __name__ == "__main__":
    check()
