"""Generate the four target tables for the weighted rank proof."""
from collections import Counter
from pathlib import Path
import re
import sys
import numpy as np



ALPHABET = (Path(__file__).resolve().parents[2] / "src" / "Alias29Alphabet.lean").read_text()


def targets(name, n):
    a = int(re.search(r'def '+name+r' : Nat := (0x[0-9a-fA-F]+)', ALPHABET)[1],16)
    words = [(a >> (16*i)) & 65535 for i in range(n)]
    freq = Counter(words)
    assert [z for z,f in freq.items() for _ in range(f)] == words
    entries = np.array(list(freq))
    tests = np.zeros((len(freq),len(freq)),dtype=np.uint8)
    for t in range(4):
        digit = (entries >> (4*t)) & 15
        tests += (digit[:,None] <= digit[None,:]).astype(np.uint8) << t
    counts = np.array(list(freq.values()))
    below = np.array([((tests & m)==0) @ counts for m in range(16)]).T.tolist()
    return [(f,z,sum(v << (16*m) for m,v in enumerate(row)))
            for (z,f),row in zip(freq.items(),below)]


def render(b, rows):
    data = ',\n   '.join(f'⟨{f},{z},0x{p:x}⟩' for f,z,p in rows)
    return f"""import Uniform2754LateWeightedTargets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Rank

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 5000000

def table{b} : List Target :=
  [{data}]

theorem checked{b} : checkTable {b} table{b} = true := by decide +kernel
#print axioms checked{b}
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
"""


if __name__ == '__main__':
    for b,name,n in [(0,'top',255),(1,'second',255),(2,'middle',1445),(8,'last',2025)]:
        rows = targets(name,n)
        Path(sys.argv[1],f'Uniform2754LateWeightedTable{b}.lean').write_text(render(b,rows))
