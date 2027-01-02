"""Screen removal of the checked high-load frames, preserving the low-load proofs."""
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_entry_edges_2752 import graph, ROOT, walk


def reduced(n):
    # Opening totals need no cache. At block one only the two
    # opening shapes with y=z=0 and ty=tz=0 can be requested.
    opening = 2*(n+1) + 4*sum(min(10,j)+1 for j in range(n+1))
    pool = 2*(n+1)
    one = 4*sum((j+1)*(1+(n-j+3)//4) for j in range(min(10,n)+1))
    two = 8*sum((j+1)*(1+(n-j-y+3)//4)
                for j in range(min(5,n)+1) for y in range(min(9,n)-j+1))
    three = 16*sum((j+1)*comb(min(n,9)-j+2,2) for j in range(min(5,n)+1))
    return 3*opening + 9*(pool+one+two+three)


def main():
    ref = "fa76a6e26b7d657aceedc67aeb2d9429e30c44dc"
    edges, sizes = graph(ref, ROOT)
    edge = ("Uniform2752LatePort", "LateDirectChecked")
    assert edge[1] in edges[edge[0]]
    retained = walk(edges, edge)
    lost = edges.keys() - retained.keys()
    for module in ("Uniform2752LateDirectLow", "LateDirectBankVerified", "LateDirectSixFees"):
        assert module in retained
    print("exclusive", len(lost), sum(sizes[m] for m in lost))
    for prefix in ("LateDirectFrames", "LateDirectReady", "LateDirectTables", "LateDirectCodec"):
        names = [m for m in lost if m.startswith(prefix)]
        print(prefix, len(names), sum(sizes[m] for m in names))

    def slots(n):
        return 48 * comb(n+4, 4) + 2*(n+1)

    for n in (6, 28):
        print("slots", n, slots(n), 15*slots(n), reduced(n))
    print("all", sum(15*slots(n) for n in range(7, 29)),
          sum(reduced(n) for n in range(7, 29)))


if __name__ == "__main__":
    main()
