"""Check owner root write separation and entry bounds."""


def check():
    changed = (0x101040+28) & ~7
    assert changed == 0x101058
    assert 0x80000 <= changed < 0xff6000
    fixed = [0x100000, 0x100010, 0x18f8, 0x18f0, 4320]
    fixed += [4328+8*i for i in range(4)]
    fixed += [0x28200+8192*k+8*j for k in range(12) for j in range(436)]
    assert changed not in fixed
    for pair in [(0x104000, 0x7fffe0), (0x7fffe0, 0x104000)]:
        for p in pair:
            assert changed < p and p % 8 == 0 and p+32 <= 0x800000
    print(len(fixed), "fixed addresses")


if __name__ == "__main__":
    check()
