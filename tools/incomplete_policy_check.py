"""Check policy coverage independently of the penalty used to choose a branch."""
from itertools import product


def stock():
    count = 0
    for inner in (0, 1):
        for last in ([7] if inner else [5, 6, 7, 8]):
            widths = [1024//(1 << j) - 512//(1 << last) for j in range(2+inner, last+1)]
            assert min(widths) > 0
            for amounts in product(range(4), repeat=len(widths)):
                for need in range(1, (256 if inner else 512)+1):
                    if sum(a*w for a,w in zip(amounts,widths)) < need:
                        continue
                    remaining = sum(amounts)
                    for a,w in zip(amounts,widths):
                        assert remaining*w >= need
                        m = min(a, (need+w-1)//w)
                        assert m <= min(remaining, (need+w-1)//w)
                        need -= m*w
                        remaining -= m
                        if need <= 0:
                            break
                        assert m == a
                    assert need <= 0
                    count += 1
                total = sum(a*w for a,w in zip(amounts,widths))
                for need in widths + [total]:
                    assert sum(a*min(w,need) for a,w in zip(amounts,widths)) >= min(need,total)
    return count


def masks():
    count = 0
    for mask, active in product(range(16), repeat=2):
        good = all(not ((mask >> i)&1 and (active >> (i+1))&1) for i in range(3))
        assert good == ((mask << 1) & active == 0)
        slots = [i for i in range(4) if mask >> i & 1]
        for amounts in product(range(4), repeat=len(slots)):
            def reverse_fold(n):
                if not n:
                    return 0
                prev = reverse_fold(n-1)
                assert prev == sum(amounts[:n-1])
                return prev + amounts[n-1]
            assert reverse_fold(len(slots)) == sum(amounts)
            count += 1
    return count


if __name__ == "__main__":
    print(stock(), "feasible inventories,", masks(), "mask orders")
