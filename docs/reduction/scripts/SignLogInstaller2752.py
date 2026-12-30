"""Check code spans and signed HT0 capacity immediates."""
import runpy
import re
from pathlib import Path



def exercise(image, direct, layer, start, seek, count, cut, joins, rows):
    """Run the installer and first seek without relying on initial heap contents."""
    mask = (1 << 64) - 1
    regs = [0] + [0x7777] * 31
    regs[2], regs[3], regs[5] = 0x18d0, 0xb2000, 0
    regs[10:13] = [0x2000, 64, 0x2040]
    mem = {}
    pc, steps, cycles = start, 0, 0
    bound = 13 + 74 * (count - 1)
    visits = []
    while pc != seek + 4 * 65:
        assert start <= pc < seek + 4 * 65 and pc % 4 == 0
        if pc == seek:
            visits.append(regs[4])
            if len(visits) == 1:
                assert cycles <= bound
                after, end = steps, regs[9]
        steps += 1
        cycles += 1
        assert steps <= bound + 13 + 18 * joins + 6
        w = image[(pc - 4096)//4]
        op, rd, f = w & 127, (w >> 7) & 31, (w >> 12) & 7
        a, b = regs[(w >> 15) & 31], regs[(w >> 20) & 31]
        imm = (w >> 20) - 4096 * (w >> 31)
        nxt = pc + 4
        if op == 0x13:
            k = imm & 63
            val = {0: a+imm, 1: a << k, 3: int(a < (imm & mask)),
                   4: a ^ imm, 5: a >> k, 7: a & imm}[f]
        elif op == 0x33:
            kind = (w >> 25, f)
            val = {(0, 0): a+b, (32, 0): a-b, (1, 0): a*b, (0, 6): a | b}[kind]
            cycles += 3 * (kind == (1, 0))
        elif op == 0x37:
            val = (w & ~4095) - (w >> 31) * (1 << 32)
        elif op == 0x63:
            if {0: a == b, 1: a != b, 7: a >= b}[f]:
                nxt = direct(pc, w)[0]
            rd = 0
        elif op == 0x6f:
            val, nxt = pc + 4, direct(pc, w)[0]
        elif op == 0x23:
            addr = a + (imm & ~31) + rd
            assert start <= pc < seek and f in (2, 3) and addr % (1 << f) == 0
            assert 0x92040 <= addr and addr + (1 << f) <= 0x92000 + 64 * count
            mem[addr] = b & 0xffffffff
            if f == 3:
                mem[addr+4] = b >> 32
            rd = 0
        else:
            assert op == 3 and f == 6
            val = mem[a+imm]
        if rd:
            regs[rd] = val & mask
        pc = nxt
    assert steps - after == 13 + 18 * joins + 6
    assert visits == [0x92000 + (64 << d) for d in range(joins+2)]
    assert regs[4] == 0x92000 + 64 * cut
    assert [regs[i] for i in (2, 3, 5, 6, 7, 10, 11, 12)] == [
        0x18d0, 0xb2000, 0, 0x92040, 0, 0x2000, 64, 0x2040]
    ptr = 0xc0000
    for j in range(1, count):
        mod, cap = next((m, c) for stop, m, c in rows if j < stop)
        base = 0x92000 + 64*j
        left = 0x92000 + 128*j if j < count//2 else 0
        assert [mem[base+k] for k in range(0, 32, 4)] == [
            ptr, ptr, ptr + 32*cap, mod, left, 0x92000 + 64*(j//2), 0, 0]
        assert [mem[base+k] for k in (48, 52, 56)] == [
            ptr + 64*cap, ptr + 64*cap, ptr + 68*cap]
        if not left:
            leaf = j-32 if j < cut else j-cut
            assert mem[base+40] == 0x80000 + 72*leaf
        ptr += 72*cap
    assert ptr <= 0xfcf000 and end == ptr
    assert mem[regs[4]+32] == 0x100 + 0x1000*layer
    print(f'HT{layer}: {count-1} frames, {steps} instructions, {cycles} cycles, end {ptr:#x}')


def check(src):
    read = runpy.run_path(str(src.parent / 'docs/reduction/scripts/SignLogBootTop2752.py'))['code']
    old = read((src / 'SignImage2752.lean').read_text())
    new = read((src / 'SignLogImage2752.lean').read_text())
    direct = runpy.run_path(str(src.parent / 'docs/reduction/scripts/SignLogReveal2752.py'))['direct']
    schedule = (src / 'SignLogHeapRows2752.lean').read_text()
    literal, spec = schedule.split('def schedule', 1)
    assert [int(x, 16) for x in re.findall(r'0x[0-9a-f]{8}', literal)] == [
        new[j] for start, end in [(0x3780, 0x3954), (0x4224, 0x4428), (0x4d50, 0x4f2c)]
        for j in range((start-4096)//4, (end-4096)//4)]
    for i, args in enumerate([(0x3780, 0x3954, 1024, 512, 8), (0x4224, 0x4428, 1984, 1024, 9),
                              (0x4d50, 0x4f2c, 1024, 512, 8)]):
        part = spec.split(f'| .ht{i} =>')[1].split('else (0,0)')[0]
        rows = [tuple(map(int, x)) for x in re.findall(r'j < (\d+) then \((\d+),(\d+)\)', part)]
        exercise(new, direct, i, *args, rows)
    packet = (src / 'SignLowerPacket.lean').read_text().split('def code :')[1].split('private theorem')[0]
    expected = [int(x, 16) for x in re.findall(r'0x[0-9a-f]{8}', packet)]
    assert len(expected) == 31 and expected[-1] == 0x73
    for seek in [0x3954, 0x4428, 0x4f2c]:
        base = (seek-4096)//4
        assert new[base:base+65] == old[base:base+65]
        assert new[base+65:base+96] == expected
    print('Three seek spans and three first packets checked')
    changed = {}
    for base, words, end in [(0x3780, 117, 0x3954), (0x4224, 129, 0x4428), (0x4d50, 119, 0x4f2c)]:
        assert base + 4 * words == end
        for pc in range(base, end, 4):
            j = (pc-4096)//4
            if old[j] == new[j]:
                continue
            vals = []
            for image in (old, new):
                high, low = image[j-1], image[j]
                assert high & 4095 == 0x937 and low & 0xfffff == 0x90913
                vals.append((high & ~4095) + (low >> 20) - 4096*(low >> 31))
            changed[pc] = vals
    assert changed == {0x37d0: [10611, 11800], 0x37e8: [2430, 2540]}
    growth = sum(72*n*(v-u) for n, (u, v) in zip([2, 4], changed.values()))
    assert growth == 202896
    print('365 words checked, HT0 capacities', changed, 'growth', growth)


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
