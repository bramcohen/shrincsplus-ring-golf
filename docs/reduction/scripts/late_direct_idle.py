"""Count the vacuous comparisons for the first block."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_closed import replay


def main(deck):
    for f in (1, 2, 3):
        rows = deck[f]
        assert all(not key[0] or not v for key, v in rows.fine.items())
        assert all(not key[0] or not v for key, v in rows.pool.items())
        fine = sum(1 for e in range(11) for l in range(11-e)
                   for k in range(11-e-l) for s in range(k+e+l+1))
        pool = sum(1 for d in range(29) for k in range(29-d) for s in range(k+d+1))
        print(f, 4*fine, 2*pool)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
