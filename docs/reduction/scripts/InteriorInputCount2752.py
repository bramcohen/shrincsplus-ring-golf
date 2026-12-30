"""Count distinct scalar projections of the frozen interior rate inputs."""
from collections import Counter
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import Uniform2752InteriorBandTicks as ticks


def rows():
    plan = here.parents[2] / 'src/Uniform2752InteriorBandPlan.lean'
    for (u, q, j, tr), choice in ticks.load(plan):
        caps = ticks.frozen.caps(q, choice)
        assert all(a < b for a, b in zip(caps, caps[1:]))
        for e in caps:
            yield u, q, e, j, bool(tr)


def main():
    keys = Counter(rows())
    assert all(m == 1 for m in keys.values())
    print('Bands', keys.total(), 'distinct projections', len(keys))
    pairs = Counter(k[:4] for k in keys)
    print('Without triple', len(pairs), 'paired', sum(m == 2 for m in pairs.values()))
    print('Groups', len({(u, q, j, tr) for u, q, e, j, tr in keys}))
    print('Ordinary slots', sum(35-j for u, q, e, j, tr in keys))


if __name__ == '__main__':
    main()
