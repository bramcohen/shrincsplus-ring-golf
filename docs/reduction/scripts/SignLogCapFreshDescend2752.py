#!/usr/bin/env python3
"""Verify the 13-step PC-bounded / sliced fresh root descent across all six
paid Wagner seek windows at 2,752 bytes.

Checks:
1. Opcode identity of word 0 (`rootTest`) and words 6..17 (`children`,
   `batchTest`, `descend`) — as well as words 18..32 (`parent`, `starts`) —
   across `TopSeek.code`, `middleCode`, and `ownerCode` (only word 3 differs
   inside the first 33 words).
2. Symbolic 13-step execution trace from `pc = base` in a fresh root state
   (`x4 = x6 = rootAddr`, `x7 = 0`, `LEFT = rootAddr + 64`, `STEP = step`,
   `CUR = 0`) for every half-step parity `step % 2 in {0, 1}`:
   - exact step count = 13, exact cycle count = 13, zero ECALL instructions;
   - exact visited pre-step word indices = [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
   - every pre-step PC lies strictly in `[base, base + 72)` (`4 * 18` bytes)
     and `[base, base + 132)` (`4 * 33` bytes);
   - post-state lands at `pc = base` with `x4 = x9 = drawChild`, `x8 = peerChild`,
     `x13 = step`, `x14 = step % 2`, `x16 = 0`, and memory/persistent regs unchanged.
3. Disjointness of `[base, base + 72)` and `[base, base + 132)` from all lower
   and owner stopped-interpreter cut PCs across all six paid seek sites.
"""

from __future__ import annotations

TOP_SEEK_CODE: list[int] = [
    0x00620C63, 0x00426403, 0x00826483, 0x26947863, 0x01026403, 0x0E040863,
    0x01826683, 0x0016F713, 0x00671793, 0x01026403, 0x00F404B3, 0x0407C793,
    0x00F40433, 0x01C26803, 0x02081463, 0x0A039063, 0x00048213, 0xFBDFF06F,
    0x00020493, 0x01426203, 0x01826683, 0x0016F713, 0x0404C413, 0x00046803,
    0x0004EA03, 0x0016DA93, 0x005A9A93, 0x015A0A33, 0x00046B03, 0x015B0B33,
    0x00571A93, 0x015B0B33, 0x00038C63, 0x02C4EA83, 0x055A7263, 0x02C46A83,
    0x015B6463, 0x000A8B13, 0x018A6A83, 0x03687863, 0x01886B83, 0x02080813,
    0xFF7A9AE3, 0x01022E23, 0x00071863, 0x000A0893, 0xFE080913, 0x0D00006F,
    0xFE080893, 0x000A0913, 0x0C40006F, 0x00168693, 0x00D22C23, 0x00022E23,
    0xF29FF06F, 0x00046803, 0x02C46A03, 0x410A0A33, 0x02C4EA83, 0x015A0A33,
    0x0004EA83, 0x415A0A33, 0x005A5A13, 0x1946F063, 0xF61FF06F,
]


def make_owner_code() -> list[int]:
    ws = list(TOP_SEEK_CODE)
    ws[3] = 0x24947663
    ws[47] = 0x0AC0006F
    ws[50] = 0x0A00006F
    ws[63] = 0x1546FE63
    return ws


def retarget(w: int) -> int:
    table = {
        0x24947663: 0x2A947863,
        0x0AC0006F: 0x1100006F,
        0x0A00006F: 0x1040006F,
        0x1546FE63: 0x1D46F063,
    }
    return table.get(w, w)


def make_middle_code() -> list[int]:
    return [retarget(w) for w in make_owner_code()]


SITES: list[tuple[str, int, str, set[int], int]] = [
    ("lower.ht0", 0x3954, "code", {0x3D20, 0x3DFC}, 0x92040),
    ("lower.ht1", 0x4428, "middle", {0x4834, 0x4910}, 0x92040),
    ("lower.ht2", 0x4F2C, "middle", {0x5338, 0x5414}, 0x92040),
    ("owner.four", 0x7798, "owner", {0x8CE8, 0x136C}, 0x101040),
    ("owner.five", 0x7F7C, "owner", {0x8CE8, 0x136C}, 0x101040),
    ("owner.six", 0x87E0, "owner", {0x8CE8, 0x136C}, 0x101040),
]


def sign_ext(val: int, bits: int) -> int:
    sign_bit = 1 << (bits - 1)
    return (val & (sign_bit - 1)) - (val & sign_bit)


def step_rv64_descend(
    slice_words: list[int],
    base: int,
    pc: int,
    regs: dict[int, int],
    mem32: dict[int, int],
) -> int:
    """Execute one RV64I instruction from `slice(base, slice_words)`."""
    assert pc >= 0x1000 and pc % 4 == 0
    idx = (pc - base) // 4
    assert 0 <= idx < len(slice_words), f"PC {pc:#x} outside slice at {base:#x}"
    w = slice_words[idx]
    assert w != 0 and (w & 0x7F) != 0x73, "No zero word or ECALL allowed"
    opcode = w & 0x7F
    rd = (w >> 7) & 0x1F
    funct3 = (w >> 12) & 0x7
    rs1 = (w >> 15) & 0x1F
    rs2 = (w >> 20) & 0x1F
    funct7 = (w >> 25) & 0x7F
    mask64 = (1 << 64) - 1

    def r(i: int) -> int:
        return 0 if i == 0 else regs.get(i, 0)

    def wr(i: int, v: int) -> None:
        if i != 0:
            regs[i] = v & mask64

    if opcode == 0x63:  # BRANCH
        imm = (
            (((w >> 31) & 1) << 12)
            | (((w >> 7) & 1) << 11)
            | (((w >> 25) & 0x3F) << 5)
            | (((w >> 8) & 0xF) << 1)
        )
        off = sign_ext(imm, 13)
        if funct3 == 0x0:  # BEQ
            taken = r(rs1) == r(rs2)
        elif funct3 == 0x1:  # BNE
            taken = r(rs1) != r(rs2)
        else:
            raise AssertionError(f"Unexpected branch funct3={funct3}")
        return (pc + off) & mask64 if taken else (pc + 4) & mask64
    if opcode == 0x03 and funct3 == 0x6:  # LWU
        imm = sign_ext(w >> 20, 12)
        addr = (r(rs1) + imm) & mask64
        assert addr % 4 == 0 and addr in mem32, f"Unmapped LWU at {addr:#x}"
        wr(rd, mem32[addr] & 0xFFFFFFFF)
        return (pc + 4) & mask64
    if opcode == 0x13:  # OP-IMM
        imm = sign_ext(w >> 20, 12)
        if funct3 == 0x0:  # ADDI
            wr(rd, r(rs1) + imm)
        elif funct3 == 0x7:  # ANDI
            wr(rd, r(rs1) & (imm & mask64))
        elif funct3 == 0x4:  # XORI
            wr(rd, r(rs1) ^ (imm & mask64))
        elif funct3 == 0x1:  # SLLI
            shamt = (w >> 20) & 0x3F
            wr(rd, (r(rs1) << shamt) & mask64)
        else:
            raise AssertionError(f"Unexpected OP-IMM funct3={funct3}")
        return (pc + 4) & mask64
    if opcode == 0x33 and funct3 == 0x0 and funct7 == 0x00:  # ADD
        wr(rd, r(rs1) + r(rs2))
        return (pc + 4) & mask64
    if opcode == 0x6F:  # JAL
        imm = (
            (((w >> 31) & 1) << 20)
            | (((w >> 12) & 0xFF) << 12)
            | (((w >> 20) & 1) << 11)
            | (((w >> 21) & 0x3FF) << 1)
        )
        off = sign_ext(imm, 21)
        wr(rd, pc + 4)
        return (pc + off) & mask64
    raise AssertionError(f"Unexpected opcode {opcode:#x} in word {w:#010x}")


def check() -> None:
    owner = make_owner_code()
    middle = make_middle_code()
    variants = {"code": TOP_SEEK_CODE, "middle": middle, "owner": owner}

    for name, ws in variants.items():
        assert len(ws) == 65
        assert ws[0:1] == TOP_SEEK_CODE[0:1], name
        assert ws[6:18] == TOP_SEEK_CODE[6:18], name
        assert ws[18:33] == TOP_SEEK_CODE[18:33], name

    expected_indices = [0] + list(range(6, 18))
    assert len(expected_indices) == 13

    for site_name, base, kind, cuts, root_addr in SITES:
        assert 0x1000 <= base and base % 4 == 0
        assert base + 4 * 33 < (1 << 64)
        for cut_pc in cuts:
            assert not (base <= cut_pc < base + 4 * 18), (site_name, hex(cut_pc))
            assert not (base <= cut_pc < base + 4 * 33), (site_name, hex(cut_pc))

        for slice_len in (18, 33):
            front = variants[kind][:slice_len]
            for step in (0, 1, 2, 17, 511):
                regs = {
                    1: 0xDEAD0000,
                    4: root_addr,
                    6: root_addr,
                    7: 0,
                    26: 11,
                }
                mem32 = {
                    root_addr + 16: root_addr + 64,
                    root_addr + 24: step,
                    root_addr + 28: 0,
                }
                pc = base
                visited_indices: list[int] = []
                for _ in range(13):
                    assert base <= pc < base + 4 * 18
                    assert pc not in cuts
                    visited_indices.append((pc - base) // 4)
                    pc = step_rv64_descend(front, base, pc, regs, mem32)

                assert visited_indices == expected_indices
                assert pc == base
                draw_child = root_addr + 64 + 64 * (step % 2)
                peer_child = root_addr + 64 + 64 * (1 - (step % 2))
                assert regs[4] == draw_child
                assert regs[9] == draw_child
                assert regs[8] == peer_child
                assert regs[13] == step
                assert regs[14] == step % 2
                assert regs[16] == 0
                assert regs[6] == root_addr and regs[7] == 0 and regs[26] == 11
                assert regs[1] == 0xDEAD0000

    print(
        "OK: 13-step fresh root descent verified across all 6 seek sites on 18-word "
        "[base, base+72) and 33-word [base, base+132) slices (0 cut collisions)."
    )


if __name__ == "__main__":
    check()
