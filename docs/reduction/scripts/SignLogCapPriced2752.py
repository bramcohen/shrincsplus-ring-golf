"""Check ordered distinctness, prefix truncation, and the three event partitions."""
from itertools import permutations, product


def walk(seq, budget):
    for step in seq:
        if step == 1:
            return False
        if step == 2:
            budget -= 1
            if budget == 0:
                return True
    return True


def check():
    for old, cap in ((722181, 1150000), (898520, 1100000),
                     (1090041, 1090041), (1328199, 1328199)):
        assert 0 < old <= cap < 2**256
        print(old, cap, cap-old)
    bad_prefix = count = 0
    for length in range(5):
        for order in permutations(range(4), length):
            for overflow in (False, True):
                old = length < 2
                extra = length < 4
                events = (old, not old and overflow, not old and not overflow and extra)
                assert sum(events) <= 1
                if old or overflow:
                    continue
                assert len(set(order)) == len(order) >= 2
                assert extra or len(order) == 4
                for table in product(range(3), repeat=4):
                    answers = [table[i] for i in order]
                    for budget in (1, 2, 14):
                        full = walk(answers, budget)
                        prefix = walk(answers[:2], budget)
                        assert not full or prefix
                        bad_prefix += int(prefix and not full)
                        count += 1
    assert bad_prefix > 0
    print(count, "cases,", bad_prefix, "prefix-only failures")


if __name__ == "__main__":
    check()
