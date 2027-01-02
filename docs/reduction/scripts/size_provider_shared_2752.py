"""Measure the v10 provider pools after the SharedRows change."""
from functools import partial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_provider_v9_2752 import alternatives, inventory

PACKER = "cc253bda981003a207fd69483d4787321c634b51"
SOURCE = "d45d5499ce94c6499e5dd9ea2fbdf94b1adfb3b0"


if __name__ == "__main__":
    inventory.main(PACKER, SOURCE, partial(alternatives, combined=True))
