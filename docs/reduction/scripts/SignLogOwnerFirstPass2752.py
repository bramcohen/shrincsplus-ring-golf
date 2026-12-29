"""Check owner debit, veto and refusal boundaries with winning suffixes."""
from itertools import product


def check():
    checks = 0
    for pad, slots, draw, hit, win_tail, veto in product(
        range(14), (1, 2, 1150000, 2**32 - 1), *(range(2),)*4
    ):
        if hit and not draw:
            continue
        new_pad = pad + int(draw and not hit)
        status = 1 if hit else 4 if new_pad == 14 else 0
        tail = win_tail and slots > 1 and new_pad < 14
        won = hit or tail
        if not won or (hit and veto):
            continue
        selected = status == 1 and not veto
        resumed = status == 0 and slots > 1
        assert selected != resumed
        if resumed:
            assert tail and (slots - 1) % 2**32 > 0
        checks += 1
    callback = 22 + 17 + 1 + 12200 + 25
    assert callback == 12265
    total = 1150000 * callback + 700000000 + 84845
    assert total < 67017582400
    print(checks, "winning boundary cases,", total, "isolated owner steps")


if __name__ == "__main__":
    check()
