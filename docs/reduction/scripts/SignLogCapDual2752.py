"""Check alias cases for aligned record labels, links and adjacent head slots."""


def check():
    for start in (0xc0000, 0x104000):
        records = [start+32*i for i in range(256)]
        heads = [start+32*256+4*i for i in range(128)]
        labels = {p+d for p in records for d in (0, 8)}
        for slot in heads+[p+28 for p in records]:
            assert slot & ~7 not in labels
        assert all((a & ~7) == (b & ~7) and a != b for a, b in zip(heads[::2], heads[1::2]))
    print("768 terminal addresses and 128 adjacent head pairs")


if __name__ == "__main__":
    check()
