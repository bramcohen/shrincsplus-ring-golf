"""Regenerate all Product rank edges and compare the old packed bank."""
from collections import defaultdict
from pathlib import Path
from hashlib import sha256
import re
import sys

root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root))
from generators import CandidateProductRows as rows


def check(edges):
    data = (root / 'src/Uniform2752FinalPProductEBankDefs.lean').read_text()
    ref = {}
    for a,b,c,d,xs in re.findall(r'^  \| (\d+), (\d+), (\d+), (\d+) => \[([^\]]+)\]',data,re.M):
        ref[tuple(map(int,(a,b,c,d)))] = [int(x,16) for x in xs.split(',')]
    bank = defaultdict(list)
    widths = []
    for (sh,r,k,m,a,b),row in sorted(edges.items()):
        if sh == 3:
            continue
        assert sh in (0,1,2,4,5) and r < 3 and k+m <= 8 and m <= 4
        assert a+b <= k+m and len(row) == 21
        mask = payload = count = 0
        for i,v in enumerate(row):
            assert 0 <= v < 2**60
            if v:
                mask |= 1 << i
                payload |= v << (60*count)
                count += 1
        packet = a | b<<4 | mask<<8 | payload<<29
        bank[sh,r,k,m].append(packet)
        widths.append(count)
    assert ref == bank
    assert len(bank)==234 and len(widths)==5138
    print('groups',len(bank),'edges',len(widths),'slots',21*len(widths),
          'nonzero',sum(widths),'max',max(widths))
    print('packed',sha256(rows.serialized(bank)).hexdigest())
    print('by-shape',*(sum(len(v) for key,v in bank.items() if key[0]==sh)
                       for sh in [0,1,2,4,5]))


if __name__ == '__main__':
    check(rows.generate()[1])
