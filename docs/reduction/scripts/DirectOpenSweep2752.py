"""Use a common rank table for the full direct prefix price comparison."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import DirectOpenRanks2752 as R

G = R.G


def main():
    assert __debug__
    source = G.sat.books()
    table = G.sat.terminal_inputs()
    tags = R.broaden(28,source[2],6,0,0)
    data = (*source[:2],tags,*source[3:])
    for q in range(3,29):
        n = G.evaluate(q,data,table)
        print(q,"6,0,0",G.sat.up(10**6*n,G.X),flush=True)


if __name__ == "__main__":
    main()
