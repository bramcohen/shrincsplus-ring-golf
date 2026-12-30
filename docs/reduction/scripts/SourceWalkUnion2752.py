"""Count nonzero load-six Walk terminal states across installed widths."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import streams, walk


def main():
    rows = []
    for u in (16, 32, 64):
        tail = next(states for b, _, _, _, states in walk(u) if b == 6)
        rows.append(({k for k, v in tail if v},
                     {k for k, v in list(streams(u, 6))[6].items() if v}))
    for group in zip(*rows, strict=True):
        print([len(r) for r in group], len(set.union(*group)), len(set.intersection(*group)))


if __name__ == "__main__":
    main()
