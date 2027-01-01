"""Address check for SignLogCapMenuRebase2752.md."""


def protected(z):
    return (z < 0x1928 or 0x44000 <= z < 0x48000 or 0x800000 <= z) and (
        z != 0x18F8 and z != 0x2008
        and not 0x4000 <= z < 0x4060
        and not 0x42000 <= z < 0x420A8
        and not 0x100010 <= z < 0x100070
    )


def main():
    rows = {
        0x44000 + 64 * (4 * owner + 2 * side + e) + offset
        for owner in range(64)
        for side in range(2)
        for e in range(2)
        for offset in (0, 8, 16, 32, 40, 48)
    }
    nonces = {(0xFFB400 + 2 * k + e) & ~7 for k in range(25) for e in range(2)}
    assert len(rows) == 1536 and max(rows) == 0x47FF0
    assert len(nonces) == 7
    assert all(protected(z) for z in rows | nonces | {4320, 5120})
    assert all(protected(z) for z in range(0x44000, 0x48000))
    assert [z for z in range(0x1928) if not protected(z)] == [0x18F8]
    print(f"{len(rows)} source words, {len(nonces)} nonce words, one low exception")


if __name__ == "__main__":
    main()
