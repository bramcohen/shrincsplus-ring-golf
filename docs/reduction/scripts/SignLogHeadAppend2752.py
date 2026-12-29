"""Replay the indexed append loop on linked records including cutoff cases."""
from pathlib import Path
import runpy


WORDS = [0x02080463, 0x00083983, 0x00d99663, 0x00883983, 0x02f98063,
         0xfff88893, 0x00088c63, 0x01c80913, 0x01c86803, 0xfddff06f,
         0x00892023, 0x02c08067, 0x27008067]


def walk(records, low, high, credit):
    pc = 0x3c78
    ptr = 0x30000
    pending = 0x40000
    mem = {ptr: 0}
    for i, (a, b) in enumerate(records):
        p = 0x50000+32*i
        mem[ptr] = p
        mem[p] = a
        mem[p+8] = b
        ptr = p+28
        mem[ptr] = 0
    end = ptr
    before = mem.copy()
    regs = [0]*32
    regs[1], regs[8], regs[13], regs[15] = 0x6000, pending, low, high
    regs[16], regs[17], regs[18] = mem[0x30000], credit, 0x30000
    for step in range(1, 10*credit+1):
        ins = WORDS[(pc-0x3c78)//4]
        op, rd, f, a, b = ins & 127, ins >> 7 & 31, ins >> 12 & 7, ins >> 15 & 31, ins >> 20 & 31
        imm = (ins >> 20) - ((ins >> 31) << 12)
        pc += 4
        if op == 99:
            if (regs[a] == regs[b]) != bool(f):
                pc += ((ins >> 7 & 30) + (ins >> 25 & 63)*32) - 4
        elif op == 3:
            regs[rd] = mem[regs[a]+imm]
        elif op == 19:
            regs[rd] = regs[a]+imm
        elif op == 35:
            assert regs[a] == end and regs[b] == pending
            mem[end] = pending
        elif op == 111:
            assert ins == 0xfddff06f
            pc -= 40
        elif op == 103:
            ok = len(records) < credit and (low, high) not in records
            assert imm == (44 if ok else 624)
            if ok:
                before[end] = pending
            assert mem == before
            return step
        else:
            raise AssertionError(hex(ins))
    raise AssertionError('exceeded credit')


def check(src):
    cap = src / 'SignLogCode2752.lean'
    if cap.exists():
        read = runpy.run_path(str(src.parent/'docs/reduction/scripts/SignLogHeadClear2752.py'))['read']
        code = read(cap.read_text())
        j = (0x3c78 - 4096)//4
        assert code[j:j+len(WORDS)] == WORDS
    peak = 0
    for n in range(257):
        for low in (0, 1):
            records = [(low, i) for i in range(n)]
            for high in (2**64-1, 0, max(0, n-1), n):
                peak = max(peak, walk(records, 1, high, 256))
    print(f'Lengths 0..256, peak {peak} ordinary instructions')


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[3] / 'src')
