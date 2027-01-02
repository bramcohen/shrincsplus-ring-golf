"""Retain the certified prefix tables and terminal degrees through eight."""

from pathlib import Path
from types import SimpleNamespace
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_blocks import generate, replay
from late_direct_codec import compact


def keep(deck):
    def low(table):
        return {key: rows for key, rows in table.items() if sum(key[1:]) <= 8}
    return {f: x if f < 6 else SimpleNamespace(radix=x.radix, fine=low(x.fine), pool=low(x.pool))
            for f, x in deck.items()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(compact(generate(keep(replay.R.generate(verify=True)))), end="")
