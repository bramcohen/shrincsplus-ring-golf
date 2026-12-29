"""Check key-word tags and preservation through three table updates."""
from itertools import product


def check():
    keys = [word for word in range(1 << 16)
            if word % 256 < 2 and (word >> 12) % 16 == 3]
    assert len(keys) == 32 and 3 not in keys
    for inside, original, paint, row, tape, classified in product((0, 1), repeat=6):
        for word in keys:
            key = word & 255 < 2 and word >> 12 == 3
            locked = inside and (key or (not classified and word != 3))
            in_row = inside and classified and not key
            initial = original if inside else 0
            painted = (original if locked else paint) if inside else 0
            installed = row if in_row else painted
            visible = tape if word == 3 else installed
            assert visible == initial
    print("32 low-word patterns and 2048 substitution cases checked")


if __name__ == "__main__":
    check()
