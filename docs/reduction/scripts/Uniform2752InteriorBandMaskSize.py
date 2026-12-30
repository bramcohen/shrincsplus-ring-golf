"""Dump the 192 word-law mask tables of the Python Fold and report their size.

Usage: python3 -I -B docs/reduction/scripts/Uniform2752InteriorBandMaskSize.py OUT

For book 0..3, support 0..15 and force -1 (none) or a set support bit (day d = force+1
in Uniform2752InteriorBandCore.masks), writes one line per table to OUT:
  book support force <repr of sorted list of ((c, h, m), (packed, sum))>
from Uniform2754WorkerThreeInteriorFold.masks, then prints the per-book size of the
decimal values (chars of both numbers plus 6 per entry) and the sha256 of OUT.
The Python layout keys entries by (c, h, m); Lean's MaskTab nests them [c][m][h].
"""
import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInteriorFold as Fo


def main(out):
    tot = 0
    with open(out, "w") as f:
        for book in range(4):
            sz = cnt = 0
            for s in range(16):
                for force in [-1] + [l for l in range(4) if s >> l & 1]:
                    p = Fo.masks(book, s, force)
                    cnt += 1
                    sz += sum(len(str(a)) + len(str(b)) + 6 for a, b in p.values())
                    f.write("%d %d %d %r\n" % (book, s, force, sorted(p.items())))
            tot += sz
            print("book", book, "tables", cnt, "chars %.1f KB" % (sz / 1e3), flush=True)
    print("total %.1f MB" % (tot / 1e6))
    print("sha256", hashlib.sha256(open(out, "rb").read()).hexdigest())


if __name__ == "__main__":
    main(sys.argv[1])
