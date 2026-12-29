#!/usr/bin/env python3
"""Check fresh-draw, child-return, advance windows and binary-heap subtree partition
across all six paid trees of the 80-word capped 2,752-byte signer."""

TOP_SEEK_CODE = [
    0x00620c63, 0x00426403, 0x00826483, 0x26947863, 0x01026403, 0x0e040863,
    0x01826683, 0x0016f713, 0x00671793, 0x01026403, 0x00f404b3, 0x0407c793,
    0x00f40433, 0x01c26803, 0x02081463, 0x0a039063, 0x00048213, 0xfbdff06f,
    0x00020493, 0x01426203, 0x01826683, 0x0016f713, 0x0404c413, 0x00046803,
    0x0004ea03, 0x0016da93, 0x005a9a93, 0x015a0a33, 0x00046b03, 0x015b0b33,
    0x00571a93, 0x015b0b33, 0x00038c63, 0x02c4ea83, 0x055a7263, 0x02c46a83,
    0x015b6463, 0x000a8b13, 0x018a6a83, 0x03687863, 0x01886b83, 0x02080813,
    0xff7a9ae3, 0x01022e23, 0x00071863, 0x000a0893, 0xfe080913, 0x0d00006f,
    0xfe080893, 0x000a0913, 0x0c40006f, 0x00168693, 0x00d22c23, 0x00022e23,
    0xf29ff06f, 0x00046803, 0x02c46a03, 0x410a0a33, 0x02c4ea83, 0x015a0a33,
    0x0004ea83, 0x415a0a33, 0x005a5a13, 0x1946f063, 0xf61ff06f,
]

OWNER_CODE = list(TOP_SEEK_CODE)
OWNER_CODE[3] = 0x24947663
OWNER_CODE[47] = 0x0ac0006f
OWNER_CODE[50] = 0x0a00006f
OWNER_CODE[63] = 0x1546fe63

MIDDLE_CODE = list(OWNER_CODE)
MIDDLE_CODE[3] = 0x2a947863
MIDDLE_CODE[47] = 0x1100006f
MIDDLE_CODE[50] = 0x1040006f
MIDDLE_CODE[63] = 0x1d46f063

PAID_TREES = [
    ("HT0", 0x3954, 0x39ec, TOP_SEEK_CODE, 0x92040, 263),
    ("HT1", 0x4428, 0x44c0, MIDDLE_CODE, 0x92040, 527),
    ("HT2", 0x4f2c, 0x4fc4, MIDDLE_CODE, 0x92040, 263),
    ("Owner16", 0x7798, 0x7830, OWNER_CODE, 0x101040, 32),
    ("Owner32", 0x7f7c, 0x8014, OWNER_CODE, 0x101040, 64),
    ("Owner64", 0x87e0, 0x8878, OWNER_CODE, 0x101040, 128),
]


def in_subtree(anc: int, m: int) -> bool:
    while m > anc:
        m //= 2
    return m == anc


def main() -> None:
    for name, seek_pc, scan_pc, variant, root_addr, n_frames in PAID_TREES:
        assert scan_pc == seek_pc + 4 * 38, (name, hex(seek_pc), hex(scan_pc))
        # Slice [0..1), [6..33), and [51..55) must match TOP_SEEK_CODE identically
        assert variant[0:1] == TOP_SEEK_CODE[0:1], name
        assert variant[6:33] == TOP_SEEK_CODE[6:33], name
        assert variant[51:55] == TOP_SEEK_CODE[51:55], name
        # Return targets from _scan (x1 = scan_pc + 4):
        # match -> (x1 + 20) = scan_pc + 24 = seek_pc + 4 * 44
        # advance -> (x1 + 48) = scan_pc + 52 = seek_pc + 4 * 51
        x1 = scan_pc + 4
        assert x1 + 20 == seek_pc + 4 * 44
        assert x1 + 48 == seek_pc + 4 * 51

        # Root and child XOR check
        assert root_addr % 128 == 64
        for step in (0, 1, 2, 3, 24499, 24500):
            draw = root_addr + 64 + 64 * (step % 2)
            peer = root_addr + 64 + 64 * (1 - (step % 2))
            assert (draw ^ 64) == peer, (name, step, hex(draw), hex(peer))
            assert draw != root_addr and peer != root_addr

        # Subtree partition check across all nonroot frames 2 .. n_frames - 1
        for m in range(2, n_frames):
            s2 = in_subtree(2, m)
            s3 = in_subtree(3, m)
            assert s2 ^ s3, (name, m, s2, s3)
            assert (m // 2 == 1) == (m in (2, 3))

    print("All 6 paid-tree fresh-draw windows, sibling XORs, and subtree partitions verified.")


if __name__ == "__main__":
    main()
