"""Check a mask-independent bound, without counting masks by weight."""

from functools import cache
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import late_direct_mass as common


@cache
def bound(i, k, d):
    w = 16*common.replay.R.R
    return 1024*w**(k+1)*sum(
        d**(2*h)*(20*w*w)**h*(16*w)**(d-2*h)
        for h in range(min(d//2, 4)+1)
    )


def main(deck):
    with patch.object(common, "mass", bound):
        common.main(deck)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(common.replay.R.generate(verify=True))
