"""Emit independently checked rank rows for a fixed middle-block degree."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixRank import group, kind


def bit(value):
    return "true" if value else "false"


def entry(k, e, late):
    stem = f"r{k}{e}{late}"
    for i in range(2):
        for h in range(2):
            key = f"{stem}{i}{h}"
            args = f"{k} {e} {late} {bit(i)}"
            words = []
            for tag, row in enumerate(group(kind(16, 2), k, e, late, i, h)):
                assert max(row) < 2**512
                value = sum(x << (512*s) for s, x in enumerate(row))
                words.append(str(value))
                print(f"private theorem {key}t{tag} : directMatrix 16 2 {args} true {bit(h)} {tag} =")
                print(f"    {value} := by decide +kernel")
            print(f"private def {key} : Line {args} {bit(h)} :=")
            print(f"  line {args} {bit(h)}")
            for word in words:
                print(f"    {word}")
            print("    " + " ".join(f"{key}t{tag}" for tag in range(4)))
    print(f"private def {stem} : ∀ i h, Line {k} {e} {late} i h")
    for i in range(2):
        for h in range(2):
            print(f"  | {bit(i)}, {bit(h)} => {stem}{i}{h}")
    print()


def emit(m, lo, hi):
    assert 0 <= m <= 6 and 0 <= lo <= hi <= min(m, 5)
    name = f"Degree{m}From{lo}To{hi}"
    print(f"""import RetainRankTable2752

namespace RetainPacked2752.Lookup.{name}
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536
""")
    args = []
    for n in range(lo, hi+1):
        for e in range(n+1):
            k, late = m-n, n-e
            entry(k, e, late)
            args.append(f"{k} {e} {late} r{k}{e}{late}")
    print("def insert (b : Book) : Book :=")
    for row in args:
        print(f"  let b := put b {row}")
    print(f"  b\n\nend RetainPacked2752.Lookup.{name}")


if __name__ == "__main__":
    emit(*map(int, sys.argv[1:]))
