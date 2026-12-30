"""Check the HT3 interval and replay the loaded launch with the local synthetic fixture."""
from hashlib import sha256
from pathlib import Path
import re
from struct import unpack
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeSignerVisit as visit
from Uniform2754WorkerThreeSignerSlots import Image, ROM, STATE, literal

START, STOP, SEEK = 0x5808, 0x621c, 0x5a3c


class AtSeek(Exception):
    pass


class Launch(Image):
    def get(self, p, n=8):
        word = super().get(p, n)
        if p+n > ROM:
            assert ROM <= p and p+n <= 1 << 24
            assert word == int.from_bytes(self.payload[p-ROM:p-ROM+n], 'little')
            self.reads.add((p, n))
        return word


def check(src):
    old = (src / 'SignImage2752.lean').read_text()
    capped = src / 'SignLogCode2752.lean'
    if capped.exists():
        cap = capped.read_text()
        digest = 'eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3'
        count = 134
    else:
        cap = (src / 'SignLogImage2752.lean').read_text()
        digest = '955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5'
        count = 54
    vm = Launch(old)
    vm.reads = set()
    vm.payload = literal(old, 8)
    assert len(vm.payload) == 40960 and ROM == 0xff6000
    assert 'def image : Image := ⟨code, payload⟩' in old
    assert 'def image : Image := ⟨code, Signer.payload⟩' in cap
    code = literal(cap, 32)
    assert sha256(code).hexdigest() == digest
    words = unpack('<8006I', code)
    diff = [i for i, (x, y) in enumerate(zip(vm.ops, words)) if x != y]
    listed = re.search(r'def changed : List Nat := \[([^]]+)\]', cap)[1]
    assert diff == [int(i) for i in listed.split(',')] and len(diff) == count
    lo, hi = (START-4096)//4, (STOP-4096)//4
    assert hi <= len(vm.ops) and vm.ops[lo:hi] == words[lo:hi]
    print('changed', len(diff), 'unchanged HT3 words', hi-lo, 'shared data', len(vm.payload), flush=True)

    vm.x[2] = ROM
    vm.put(0, visit.SECRET, 32)
    vm.put(48, visit.MESSAGES[0], 32)
    assert vm.run(4096, START) == START
    assert (vm.x[1], vm.x[2], vm.x[11]) == (0x1010, STATE, 0)
    vm.reads.clear()
    steps = calls = 0
    visited = set()

    def trace(pc, w):
        nonlocal steps, calls
        if pc == SEEK and calls == 380724:
            raise AtSeek
        assert START <= pc < STOP and w == words[(pc-4096)//4]
        visited.add(pc)
        steps += 1
        calls += w == 0x73
        assert calls <= 380724

    try:
        vm.run(START, 0x1010, trace=trace, reply=visit.table, limit=31226466)
    except AtSeek:
        assert steps <= 31226465 and vm.x[2] == STATE
        assert vm.x[28] == 0x92000 + 64*823
        assert vm.get(0xb2000) == 0x1010
    else:
        raise AssertionError('early return')
    print('steps', steps, 'calls', calls, 'distinct PCs', len(visited), 'distinct data reads', len(vm.reads))


if __name__ == '__main__':
    check(HERE.parents[2] / 'src')
