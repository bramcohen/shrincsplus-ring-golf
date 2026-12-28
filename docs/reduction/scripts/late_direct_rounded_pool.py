"""Round the pooled terminal table before evaluating the block invoices."""

from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import late_direct_full_bills as bills
from late_direct_round_rates import quantized
from late_direct_six import I, replay


def pack(values):
    base=min(x.bit_length() for x in values if x)-15
    assert 0 <= base < 512
    data=base
    for j,x in enumerate(values):
        if not x:
            continue
        y=quantized(x,14)
        shift=y.bit_length()-14
        code=((shift-base)<<13)+(y>>shift)-8192
        assert 0 < code < 2**18
        data += code << (9+18*j)
    for j,x in enumerate(values):
        c=(data >> (9+18*j)) & 262143
        y=0 if not c else ((8192+(c & 8191)) << ((c>>13)+(data&511)))
        assert y == (quantized(x,14) if x else 0)
    return data


def evaluate(deck):
    original = I.V.pool_table
    tables = {}

    def upper(p, n):
        values = original(p, n)
        raw = [values[s, j-s] for j in range(n+1) for s in range(j+1)]
        tables[n, p] = pack(raw)
        return {q: quantized(x, 14) if x else 0 for q, x in values.items()}

    with patch.object(I.V, "pool_table", upper):
        cells, pages, charges = bills.evaluate(deck)
    assert len(tables) == 264
    print("Pooled words", len(tables), "source bytes", sum(len(hex(x)) for x in tables.values()))
    return cells, pages, charges, tables


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    evaluate(replay.R.generate(verify=True))
