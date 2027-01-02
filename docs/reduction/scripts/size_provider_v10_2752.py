"""Measure the v10 provider pools on the updated RT-14c bundle."""
from functools import partial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_provider_v9_2752 import alternatives, inventory

PACKER = "cc253bda981003a207fd69483d4787321c634b51"
SOURCE = "6c4b9025e86ca74709ea88e0232226e6e2f048dc"


if __name__ == "__main__":
    inventory.main(PACKER, SOURCE, partial(alternatives, combined=True))
