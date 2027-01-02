"""Replay the RT-14c v9 provider graph with v9 body lengths and residual cuts."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
import size_provider_bodies_2752 as inventory

if __name__ == "__main__":
    inventory.main("c1dd2c8baa4ad05336a7c5bb18f679ff57dfc750",
                   "802e8935756ad70416af909034c2728daa70eaa7")
