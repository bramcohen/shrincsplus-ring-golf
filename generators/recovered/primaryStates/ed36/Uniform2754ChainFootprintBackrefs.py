"""Compact exact natural literals with a shortest parse on each entry."""
from __future__ import annotations

from functools import lru_cache
from graphlib import TopologicalSorter
import hashlib
from pathlib import Path
import re

ABC = "".join(chr(i) for i in range(35, 126) if i not in (45, 47, 92))
CAP = 7744


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def pair(v: int) -> bytes:
    return bytes(divmod(v, 88))


def longest(data: bytes, i: int, minimum: int, window: int) -> tuple[int, int]:
    """Allow the source of a copy to extend into that copy's own output."""
    start = max(0, i - window)
    if i == 0 or minimum > len(data)-i:
        return 0, 0
    pos = data.rfind(data[i:i+minimum], start, i+minimum-1)
    if pos == -1:
        return 0, 0
    lo, hi = minimum, len(data)-i
    while lo < hi:
        m = (lo+hi+1)//2
        found = data.rfind(data[i:i+m], start, i+m-1)
        if found < 0:
            hi = m-1
        else:
            lo, pos = m, found
    return lo, i-pos


@lru_cache(maxsize=8192)
def encode(v: int, width: int) -> str:
    """Minimize source bytes at the given width, including overlapping copies."""
    require(v > 0 and width in (6, 7, 8), "invalid literal")
    n = (v.bit_length()+width-1)//width
    require(n <= CAP, "oversize literal")
    data = bytes((v >> (j*width)) % (1 << width) for j in reversed(range(n)))
    cost = [0]*(n+1)
    paths: list[tuple[int, bytes]] = [(0, b"")]*n
    zeros = 0
    for i in range(n-1, -1, -1):
        x = data[i]
        zeros = zeros+1 if x == 0 else 0
        token = bytes([x]) if x < 64 else bytes([64+(x-64)//88, (x-64)%88])
        best = cost[i+1]+len(token)
        step = 1

        def consider(minimum: int, maximum: int, tag: int, extra: int, tail: bytes = b""):
            nonlocal best, step, token
            if minimum > maximum:
                return
            a, b = i+minimum, i+maximum+1
            opt = min(cost[a:b])
            price = opt+1+extra+len(tail)
            if price < best:
                best = price
                step = cost.index(opt, a, b)-i
                off = step-minimum
                if extra == 0:
                    token = bytes([tag+off])+tail
                else:
                    token = bytes([tag])+(bytes([off]) if extra == 1 else pair(off))+tail
        if zeros >= 2:
            consider(2, min(5, zeros), 67, 0)
            consider(6, min(93, zeros), 71, 1)
            consider(94, zeros, 72, 2)
        # All-zero copies are dominated by skips. A short-distance match
        # also dominates a match of the same length with a longer distance.
        near, gap = longest(data, i, max(3, zeros+1), 88)
        if near:
            suffix = bytes([gap-1])
            consider(3, min(13, near), 73, 0, suffix)
            consider(14, min(101, near), 84, 1, suffix)
            consider(102, near, 85, 2, suffix)
        if i > 88:
            minimum = max(5, near+1, zeros+1)
            far, gap = longest(data, i, minimum, CAP)
            if far:
                suffix = pair(gap-1)
                consider(5, min(92, far), 86, 1, suffix)
                consider(93, far, 87, 2, suffix)
        cost[i] = best
        paths[i] = step, token
    i = 0
    buf = bytearray([width-6])
    while i < n:
        step, token = paths[i]
        buf.extend(token)
        i += step
    require(i == n and len(buf) == cost[0]+1, "bad parse")
    return "".join(ABC[j] for j in buf)


def decode(text: str) -> int:
    pos = 0

    def read(n: int = 1) -> int:
        nonlocal pos
        require(pos+n <= len(text), "truncated token")
        x = 0
        for _ in range(n):
            x = x*88+ABC.index(text[pos])
            pos += 1
        return x
    width = 6+read()
    require(width <= 8, "bad width")
    out = bytearray()
    while pos < len(text):
        tag = read()
        if tag < 67:
            x = tag if tag < 64 else 64+88*(tag-64)+read()
            require(x < 1 << width and (out or x), "invalid digit")
            out.append(x)
        elif tag < 73:
            length = tag-65 if tag < 71 else (6+read() if tag == 71 else 94+read(2))
            out.extend(bytes(length))
        else:
            if tag < 86:
                length = tag-70 if tag < 84 else (14+read() if tag == 84 else 102+read(2))
                distance = 1+read()
            else:
                length = 5+read() if tag == 86 else 93+read(2)
                distance = 1+read(2)
            require(0 < distance <= len(out), "copy before start")
            for _ in range(length):
                out.append(out[-distance])
        require(0 < len(out) <= CAP and out[0] != 0, "bad literal length")
    require(bool(out), "empty literal")
    v = 0
    for x in out:
        v = (v << width)+x
    return v


ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintBackrefs"
IMPORT = "import " + HELPER + "\n"
# Pinned hashes use LF endings. Each count is the number of eligible fields.
TABLES = {
    "Uniform2754OutsideTripleInteriorPacked":
        ("9e4085de7b5285bd1d9ef6884757657fdea3672167007edfa7751a41497820ab", 424),
    "Uniform2754OutsideTripleInteriorFuturePacked":
        ("305a442cde77971c39c201eece1b4dec83d25058758e4908e8034e2c0b2505a8", 424),
    "Uniform2754OutsideTripleOverlapUnits":
        ("9a14172929b5a69e83e2a22ee3710cd2fbffd457e54f1a1d66cee006343c5886", 99),
    "Uniform2754ChainRimGuide":
        ("3507d31c2a664ca275a79eb434e19bb46b581409a923061bca16977f2d926f91", 746),
    "Uniform2754OutsideTripleOverlapRight":
        ("94e5904d0cc9f3d0fd199275c5692ce8b407b42901ad6281b6221ae2da94dd6f", 67),
    "Uniform2754OutsideTripleOverlapLeft":
        ("e4b1c73f5fc0aae09593fac1f27c8ed1cc73c2b6cc62cea0b0e8fe89216a9239", 67),
    "Uniform2754OutsideTripleDepleteWholeTable":
        ("1688a3bba419a303968c7c56a6871739b88eb9d116e2b06a4c6775a653f72130", 62),
    "Uniform2754OutsideTripleFutureTable":
        ("feb65200f6843a92868fe60649b349f8d3e9e0b0331d546dffa790faa8d78706", 62),
    "Uniform2754OutsideTripleExceptionTable":
        ("bd0d308f239226e1bbe6a106120aa1299d212b445314d4f1061495614cd762e7", 190),
    "Uniform2754PairedLowQ6M3":
        ("adab82b4006cd567304d5a0a20878fd7b31f91b52b2ceb238b3056c52b968b9f", 480),
    "Uniform2754PairedLowQ6M6":
        ("c5a0bd183c876315172b79d0b69bb571f490c2653b621e8bf6067e198446c9a6", 480),
    "Uniform2754SmallBase":
        ("17013502ed063e6e8be74110661e431dad2d1d14625cd522fe3ccb55e493f59a", 50),
    "Uniform2754PairedLowM17S1":
        ("99b2feb431266902d37dce1d50fe9c841fe0253f2d90fe2acfbf37705c695e96", 293),
    "Uniform2754ChainRepairCatalogue":
        ("b8e3bb4274d5b00bd171f0c6763c2eeef2f2f5710bcf0f947d7c8568eff2b3f0", 36),
}
FIELD = re.compile(r"(?<![\w.])(?:0x[0-9a-fA-F]{32,}|[0-9]{32,})(?=[,\]]?$)", re.M)
TERM = re.compile(r'\(s9_lz% "([^"]+)"\)')


def original(name: str) -> str:
    b = (ROOT / f"{name}.lean").read_bytes().replace(b"\r\n", b"\n")
    require(hashlib.sha256(b).hexdigest() == TABLES[name][0], "unreviewed input " + name)
    return b.decode("utf8")


def generate(index: int, audit: bool = False) -> tuple[str, str]:
    name = list(TABLES)[index]
    s = original(name)
    checks = []
    raw = []
    seen = 0

    def replace(m: re.Match) -> str:
        nonlocal seen
        seen += 1
        literal = m[0]
        v = int(literal, 0)
        packed = min((encode(v, k) for k in (6, 7, 8)), key=len)
        require(decode(packed) == v, "failed round trip")
        term = f'(s9_lz% "{packed}")'
        if len(term) >= len(literal):
            return literal
        checks.append(f"example : {term} = ({literal} : Nat) := rfl")
        raw.append(literal)
        return term

    def restore(m: re.Match) -> str:
        value = decode(m[1])
        source = next(fields)
        require(int(source, 0) == value, "changed value")
        return source

    output = FIELD.sub(replace, s)
    require(seen == TABLES[name][1] and bool(raw), "field layout changed in " + name)
    fields = iter(raw)
    require(TERM.sub(restore, output) == s and next(fields, None) is None, "source mismatch")
    require(len(output)+len(IMPORT) < len(s), "size regression")
    if audit:
        opts = "set_option Elab.async false\nset_option maxRecDepth 12000\n"
        return HELPER + f"Audit{index}", IMPORT + opts + "\n".join(checks) + "\n"
    return name, IMPORT + output


def overlay(indices=range(len(TABLES)), audit: bool = False) -> dict[str, str]:
    helper = (ROOT / f"{HELPER}.lean").read_text(encoding="utf8")
    files = {HELPER: helper, **dict(generate(i, audit) for i in indices)}
    graph = {m: [d for d in re.findall(r"(?m)^import ([\w.]+)$", src) if d in files]
             for m, src in files.items()}
    return {m: files[m] for m in TopologicalSorter(graph).static_order()}


if __name__ == "__main__":
    from Uniform2754ChainFootprintBatch import emit
    emit(__doc__, len(TABLES), overlay)
