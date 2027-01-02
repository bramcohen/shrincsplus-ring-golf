"""Necessary endpoint tests for sharing all eleven Sat stages."""
from fractions import Fraction as Q
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
from size_late_exact_2752 import I, bound, common, read_banks, read_level
from size_late_shared_2752 import envelope


def main():
    deck = read_banks()
    with patch.object(I.V.T, "level", read_level()), patch.object(I, "prices", common.prices), \
            patch.object(common, "mass", bound):
        for taper in (False, True):
            print("taper", taper)
            envelope(deck, Q(5, 3), (7, 28), taper)


if __name__ == "__main__":
    main()
