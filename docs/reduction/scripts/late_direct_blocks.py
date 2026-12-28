"""Check the chunked Lean representation of the two rate banks."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_rate_layout import compact, layout, replay


def blocks(entries, width):
    return [sum(x << (width*j) for j, x in enumerate(entries[i:i+256]))
            for i in range(0, len(entries), 256)]


def field(data, width, j):
    return (data[j >> 8] >> (width * (j & 255))) & ((1 << width)-1)


def stream(data, start=0):
    if len(data) == 1:
        return hex(data[0])
    m = len(data)//2
    return (f"(if j < {start+m} then\n" + stream(data[:m], start)
            + " else\n" + stream(data[m:], start+m) + ")")


def source(name, heads, body):
    return (f"def {name} : Table where\n  heads j :=\n    "
            + stream(heads).replace("\n", "\n    ")
            + "\n  body j :=\n    " + stream(body).replace("\n", "\n    ") + "\n")


def generate(deck):
    rows = compact(deck)
    out = "import LateDirectBank\n\nnamespace Uniform2754.LateProduct.Fast.Bank\n\n"
    for pooled, name in [(False, "detailTable"), (True, "poolTable")]:
        header, payload = [], []
        layout(rows, pooled, capture=(header, payload))
        h = blocks(header, 28)
        p = blocks(payload, 21)
        assert all(field(h, 28, j) == x for j, x in enumerate(header))
        assert all(field(p, 21, j) == x for j, x in enumerate(payload))
        print(name, len(h), len(p), file=sys.stderr)
        out += source(name, h, p) + "\n"
    return out + "end Uniform2754.LateProduct.Fast.Bank\n"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(generate(replay.R.generate(verify=True)), end="")
