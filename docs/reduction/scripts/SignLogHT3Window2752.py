"""Check both successors of each branch and all link uses in the HT3 builder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeSignerSlots import Image, jump_to

START, SUB, STOP = 0x5e04, 0x6164, 0x621c


def check(src):
    vm = Image((src / 'SignImage2752.lean').read_text())
    calls, returns, hashes = {}, {}, []
    for pc in range(START, STOP, 4):
        w = vm.ops[(pc-4096)//4]
        op, rd, a, b = w & 127, w >> 7 & 31, w >> 15 & 31, w >> 20 & 31
        dest = [pc+4]
        if w == 0x73:
            hashes.append(pc)
        elif op in (3, 19, 51, 55):
            assert rd not in (1, 31)
            assert op == 55 or a != 1
            assert op != 51 or b != 1
        elif op in (35, 99):
            assert a != 1 and b != 1
            if op == 99:
                dest.append(jump_to(pc, w))
        elif op == 111:
            if rd == 31:
                assert pc+4 < SUB and SUB <= jump_to(pc, w) < STOP
                calls[pc] = jump_to(pc, w)
                continue
            assert rd == 0
            dest = [jump_to(pc, w)]
        else:
            assert op == 103 and w >> 20 == 0 and rd == 0
            assert a == 1 or a == 31 and pc >= SUB
            returns[pc] = a
            continue
        for q in dest:
            assert START <= q < SUB or pc >= SUB and SUB <= q < STOP
    assert calls == {0x5ed4: SUB, 0x5f58: SUB}
    assert returns == {0x6160: 1, 0x6200: 31, 0x6218: 31}
    assert hashes == [0x5e88, 0x60ac]
    print((STOP-START)//4, 'instructions', len(calls), 'calls', len(returns), 'returns', len(hashes), 'hash sites')


if __name__ == '__main__':
    check(HERE.parents[2] / 'src')
