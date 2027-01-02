"""Replay the RT-14b provider graph with v8 body lengths and residual cuts."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
import size_provider_bodies_2752 as inventory

if __name__ == "__main__":
    inventory.main("99ac71164ce3a1eff964f6b0e448caccaaee939e")
