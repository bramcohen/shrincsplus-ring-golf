"""Partition the next late pool into retained, ordinary and repair returns."""
from itertools import product


def check():
    count = 0
    for roles in product(range(5), repeat=4):
        active = {a for a, i in enumerate(roles) if i in (1, 2)}
        live = {a for a, i in enumerate(roles) if i == 2}
        repairs = {a for a, i in enumerate(roles) if i == 3}
        early = {a for a, i in enumerate(roles) if i == 4}
        for mask in range(16):
            late = {a for a in range(4) if mask >> a & 1}
            if late.intersection(early | live):
                continue
            ordinary = late & active
            reused = late & repairs
            kept = late-(active | repairs)
            assert ordinary <= active-live
            assert len(late) == len(ordinary)+len(reused)+len(kept)
            assert late == kept | ordinary | reused
            assert len(active | repairs | early | late) == sum(
                map(len, [active, repairs, early, kept]))
            count += 1
    print(count, "late label partitions")


if __name__ == "__main__":
    check()
