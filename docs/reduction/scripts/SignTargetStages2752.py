"""Check the stage cuts against the submitted signer literals, without executing them."""

from pathlib import Path
import re


root = Path(__file__).resolve().parents[3]
source = (root / "src" / "SignImage2752.lean").read_text()
code = source.split("def code :", 1)[1].split("def payload", 1)[0]
words = []
for length, body in re.findall(r"blocks 32 (\d+) \[([^\]]*)\]", code):
    for literal in re.findall(r"0x[0-9a-fA-F]+", body):
        block = int(literal, 16)
        words.extend((block >> (32 * i)) & 0xffffffff for i in range(int(length)))
assert len(words) == 7964


def at(pc):
    offset = pc - 0x1000
    assert 0 <= offset < 4 * len(words) and offset % 4 == 0
    return words[offset // 4]


def jump(pc, link):
    op = at(pc)
    assert op & 0xfff == (link << 7) | 0x6f
    low = ((op >> 21) & 1023) << 1
    middle = ((op >> 20) & 1) << 11
    high = ((op >> 12) & 255) << 12
    return pc + low + middle + high - ((op >> 31) << 20)


# The three history arguments are saved at 64, 72, 80 relative to x2.
assert [at(0x13c0 + 4*i) for i in range(3)] == [0x05213023, 0x05313423, 0x05413823]
for call, tree, shift, miss, end, divisor, resume in (
        (0x1c84, 0x4d18, 28, 0x142c, 0x1d68, 55713, 0x1e00),
        (0x1e0c, 0x41ec, 19, 0x143c, 0x1f0c, 55563, 0x1f64),
        (0x1f70, 0x3748, 9, 0x1450, 0x2054, 54398, 0x20ac)):
    assert at(call-12) == 0x02013423
    assert at(call-8) == 0x81013583
    assert at(call-4) == (shift << 20) | 0x5d593
    assert jump(call, 1) == tree
    assert at(call+4) == 0x00400313 and at(call+8) == 0x00651463
    assert jump(call+12, 0) == 0x136c
    assert at(call+16) == 0x00051463 and jump(call+20, 0) == miss
    # LUI/ADDI for x12, JAL for the divider, and SD x12,32(x2).
    upper, lower = at(end-52), at(end-48)
    assert upper & 0xfff == 0x637 and lower & 0xfffff == 0x60613
    assert (upper & ~4095) + (lower >> 20) - ((lower >> 31) << 12) == divisor
    assert jump(end-44, 1) == 0x151c
    assert at(end-24) == 0x02c13023 and 0x18d0 + 32 == 0x18f0
    assert at(end-4) == 0x03613c23
    assert all(at(pc) != 0x73 for pc in range(end, resume, 4))
    print(f"tree {tree:#x}, miss {miss:#x}, target mod {divisor}, path exit {end:#x}")
assert jump(0x20ac, 0) == 0x69cc
