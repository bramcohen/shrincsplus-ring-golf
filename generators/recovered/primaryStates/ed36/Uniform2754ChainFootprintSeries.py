"""Regenerate the 28 SmallQ tables from the terminal words and existing histograms."""
from __future__ import annotations

from functools import lru_cache
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
PREFIX = "Uniform2754SmallQ"
HELPER = "Uniform2754ChainFootprintSeries"
BASE = "Uniform2754SmallBase"
BASE_HASH = "17013502ed063e6e8be74110661e431dad2d1d14625cd522fe3ccb55e493f59a"
# SHA-256 of the complete LF files in numeric order Q1 through Q28.
SERIES_HASH = "3dda4d723ec9e961c0ee1e9570fc6b762fd40843c07b9e0116195ca7e2f227e6"
KEYS = [(u, b) for u in (16, 32, 64) for b in range(12 if u == 16 else 5)]
ENTRY = re.compile(r"^ \| (\d+), (\d+) => (0x[0-9a-fA-F]+)$", re.M)


def raw(module: str) -> bytes:
    return (ROOT / f"{module}.lean").read_bytes().replace(b"\r\n", b"\n")


def fields(text: str, keys: list[tuple[int, int]]) -> dict[tuple[int, int], int]:
    entries = [(int(u), int(b), int(v, 16)) for u, b, v in ENTRY.findall(text)]
    if [(u, b) for u, b, v in entries] != keys:
        raise ValueError("table shape changed")
    return {(u, b): v for u, b, v in entries}


def sources() -> tuple[dict, list[str]]:
    base = raw(BASE)
    files = [raw(PREFIX + str(n)) for n in range(1, 29)]
    if hashlib.sha256(base).hexdigest() != BASE_HASH:
        raise ValueError("unreviewed SmallBase")
    if hashlib.sha256(b"".join(files)).hexdigest() != SERIES_HASH:
        raise ValueError("unreviewed SmallQ series")
    small = fields(base.decode("utf8"), [(s, k) for s in range(6) for k in range(9)])
    return small, [f.decode("utf8") for f in files]


@lru_cache(None)
def weights(n: int, p: int, q: int, w: int) -> tuple[list[int], int, int]:
    """Expand (1+4X)^w (q+pX)^(n-w) by ordinary multiplication."""
    cs = [1]
    for j in range(n):
        a, b = (1, 4) if j < w else (q, p)
        cs = [a*i+b*k for i, k in zip(cs+[0], [0]+cs)]
    return cs, 100**w, q**(n-w)*111**w


def rebuild(n: int, terminal: int, small: dict) -> dict[tuple[int, int], int]:
    if not 1 <= n <= 28 or not 0 <= terminal < 1 << (256*(n+1)):
        raise ValueError("bad input")
    rows = {(16, 11): terminal}
    radix = 1 << 192

    @lru_cache(None)
    def terms(shape: int, skip: int, k: int, m: int):
        j = k+m
        if j <= 8:
            x = small[shape, k] >> (192*9*m)
            r = 255 if shape < 4 else 1445 if shape == 4 else 2025
            den = r*(16*r)**k*(32768*r)**m
        else:
            h = 16 - 2**skip
            x = (15+radix)**k * (24*(4-skip)-h+h*radix)**m
            den = 16**k * 32768**m
        terms = [((x >> (192*i)) % radix)*12321**(j-i)*10000**i for i in range(j+1)]
        return terms, den*10000**j

    def price(u: int, b: int) -> int:
        later = rows[16 if b+1 >= 5 else u, b+1]
        t = [(later >> (256*i)) % (1 << 256) for i in range(n+1)]
        skip = 4 if b == 0 else {16: 3, 32: 2, 64: 1}[u] if b == 1 else 0
        shape = 4-skip if b < 8 else 5
        p = (0, u, u, 2*u-1, 32*u-31)[b] if b < 5 else 1
        q = (u-1, u-1, u-1, 2*(u-1), 32*(u-1))[b] if b < 5 else 1
        out = 0
        for k in range(n+1):
            width = n-k
            vals = []
            for m in range(width+1):
                cs, d = terms(shape, skip, k, m)
                vals.append((sum(c*v for c, v in zip(cs, t))+d-1)//d)
            z = 0
            for w in range(width+1):
                cs, a, d = weights(width, p, q, w)
                z = max(z, (a*sum(c*v for c, v in zip(cs, vals))+d-1)//d)
            if z >= 1 << 256:
                raise ValueError("price overflow")
            out += z << (256*k)
        return out

    for u in (16, 32, 64):
        for b in range(10 if u == 16 else 4, -1, -1):
            rows[u, b] = price(u, b)
    return rows


def overlay(indices=range(28), audit: bool = False) -> dict[str, str]:
    small, files = sources()
    result = {HELPER: raw(HELPER).decode("utf8")}
    checks = []
    for i in dict.fromkeys(indices):
        if not 0 <= i < len(files):
            raise ValueError("expected an index from 0 to 27")
        src = files[i]
        n = i+1
        name = PREFIX + str(n)
        before, val = src.split("def val : ")
        block, after = val.split("def v := lookup val\n")
        original = fields(block, KEYS)
        t = original[16, 11]
        if rebuild(n, t, small) != original:
            raise ValueError("price mismatch in " + name)
        if not before.startswith(f"import {BASE}\n") or after.count("by decide +kernel") != 4:
            raise ValueError("unexpected header or certificates")
        header = before.replace(f"import {BASE}\n", f"import {HELPER}\n", 1)
        result[name] = header + f"s9_series% val {n} {t:#x}\ndef v := lookup val\n" + after
        if audit:
            ns = f"Uniform2754.Small.Packed.Series.Q{n}"
            checks.append(f"namespace {ns}\ndef source : " + block +
                          "theorem val_eq_source : val = source := rfl\n"
                          f"#print axioms val_eq_source\nend {ns}\n")
    if checks:
        imports = "".join(f"import {name}\n" for name in result if name != HELPER)
        opts = "set_option maxRecDepth 30000\nset_option maxHeartbeats 120000000\n"
        result[HELPER+"Audit"] = imports + opts + "".join(checks)
    return result


if __name__ == "__main__":
    from Uniform2754ChainFootprintBatch import emit
    emit(__doc__, 28, overlay)
