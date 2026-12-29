"""Split a shared rank table by early count without changing its lookup interface."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainRankTable2752 import entry


def emit(m, n, part):
    assert 4 <= n <= min(m, 5) and m <= 6
    stem = f"Degree{m}From{n}To{n}"
    prefix = f"RetainRank{m}{n}{n}"
    groups = [[i] for i in range(n+1)] if n == 5 else [list(range(i, min(i+2, n+1))) for i in range(0, n+1, 2)]
    if part == "join":
        for i in range(len(groups)):
            print(f"import {prefix}Part{i}2752")
        print(f"\nnamespace RetainPacked2752.Lookup.{stem}")
        print("\ndef insert (b : Book) : Book :=")
        for i in range(len(groups)):
            print(f"  let b := Part{i}.insert b")
        print(f"  b\n\nend RetainPacked2752.Lookup.{stem}")
        return
    name = f"{stem}.Part{part}"
    print(f"""import RetainRankTable2752

namespace RetainPacked2752.Lookup.{name}
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536
""")
    k = m-n
    for e in groups[int(part)]:
        entry(k, e, n-e)
    print("def insert (b : Book) : Book :=")
    for e in groups[int(part)]:
        print(f"  let b := put b {k} {e} {n-e} r{k}{e}{n-e}")
    print(f"  b\n\nend RetainPacked2752.Lookup.{name}")


if __name__ == "__main__":
    emit(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
