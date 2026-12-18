#!/usr/bin/env python3
"""Generate a compact Store overlay and check the original source byte for byte."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PACK = "Uniform2754ChainStorePack"
STORE = "Uniform2754ChainCompactStore"
PARTS = [STORE + (str(i) if i else "Root") for i in range(11)]
HEADER = f"import {PACK}\n"
ALPHABET = "".join(chr(i) for i in range(35, 126) if i not in (45, 47, 92))
RANK = {c: i for i, c in enumerate(ALPHABET)}
MASK = (1 << 58) - 1
LITERAL = re.compile(r"0x[0-9a-f]+")
BLOCK = re.compile(r"(?m)^def (tags|protos) .*$")
PACKED = re.compile(r'\((ctags|cshapes)% "([^"]+)"\)')


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def armor(buf: int) -> str:
    digits = []
    while buf:
        v, buf = buf & MASK, buf >> 58
        for _ in range(9):
            v, d = divmod(v, 88)
            digits.append(ALPHABET[d])
        require(v == 0, "base-88 group overflow")
    return "".join(reversed(digits))


def bits(s: str) -> int:
    require(len(s) % 9 == 0, "partial group")
    buf = 0
    for i in range(0, len(s), 9):
        group = 0
        for c in s[i:i+9]:
            group = group * 88 + RANK[c]
        require(group <= MASK, "58-bit group overflow")
        buf = (buf << 58) + group
    require(buf != 0, "missing sentinel")
    return buf


def tags(word: int) -> int:
    buf = 1
    while word:
        x, word = word & ((1 << 53) - 1), word >> 53
        if not x:
            buf <<= 1
            continue
        a, b, slot = x & 0xfffff, (x >> 20) & 0xfffff, (x >> 40) & 4095
        require(x >> 52 == 1 and slot < 2048, "unknown tag format")
        require(a == 0 or (a >= 4096 and a & 2048 != 0), "unnormalized offset")
        p = ((a >> 12) << 11) | (a & 2047)
        if not b:
            require(slot == 0, "slot without a scale")
            buf = (buf << 21) | (p << 2) | 1
            continue
        require(b & 2048 != 0, "unnormalized scale")
        d = (b >> 12) - (a >> 12) + 2
        if not 0 <= d < 15:
            buf = (buf << 8) | (b >> 12)
            d = 15
        buf = (buf << 47) | (d << 43) | (slot << 32) | ((b & 2047) << 21) | (p << 2) | 3
    return buf


def unpack_tags(buf: int) -> int:
    word = 0
    for _ in range(512):
        if buf == 1:
            break
        word <<= 53
        if not buf & 1:
            buf >>= 1
            continue
        p = (buf >> 2) & 0x7ffff
        a = ((p >> 11) << 12) + 2048 + (p & 2047) if p else 0
        word += (1 << 52) + a
        if buf & 3 == 1:
            buf >>= 21
            continue
        d = (buf >> 43) & 15
        e = (buf >> 47) & 255 if d == 15 else (a >> 12) + d - 2
        b = (e << 12) + 2048 + ((buf >> 21) & 2047)
        word += (b << 20) + (((buf >> 32) & 2047) << 40)
        buf >>= 55 if d == 15 else 47
    require(buf == 1, "invalid tag sentinel or size")
    return word


def shapes(word: int) -> int:
    buf = 1
    while word:
        x, word = word & ((1 << 1029) - 1), word >> 1029
        row = [(x >> (21*i)) & 0x1fffff for i in range(49)]
        require(row[0] == 2**20 and row[-1] == 0, "unexpected prototype endpoints")
        for j in range(0, 48, 4):
            gaps = [row[k] - row[k+1] for k in range(j, j+4)]
            require(min(gaps) >= 0, "increasing prototype")
            width = max(gaps).bit_length()
            for gap in gaps:
                buf = (buf << width) + gap
            buf = (buf << 5) + width
    return buf


def unpack_shapes(buf: int) -> int:
    word = 0
    for _ in range(64):
        if buf == 1:
            break
        x = lane = 0
        for _ in range(12):
            width = buf & 31
            require(width <= 21, "excessive gap width")
            group = (buf >> 5) & ((1 << (4 * width)) - 1)
            buf >>= 5 + 4 * width
            for _ in range(4):
                lane += group & ((1 << width) - 1)
                group >>= width
                x = (x << 21) + lane
        require(lane == 2**20, "bad first lane")
        word = (word << 1029) + x
    require(buf == 1, "invalid prototype sentinel or size")
    return word


def encode(source: bytes) -> bytes:
    def line(m: re.Match[str]) -> str:
        token, pack = ("ctags", tags) if m[1] == "tags" else ("cshapes", shapes)

        def replace(lit: re.Match[str]) -> str:
            return f'({token}% "{armor(pack(int(lit[0], 16)))}")'

        body, n = LITERAL.subn(replace, m[0])
        require(n > 0, f"no hex literals in {m[1]}")
        return body

    packed, n = BLOCK.subn(line, source.decode("utf8"))
    require(n == 2, "expected tags and protos declarations")
    return (HEADER + packed).encode("utf8")


def reconstruct(source: bytes) -> bytes:
    """Invert the emitted file independently, including headers and whitespace."""
    def expand(m: re.Match[str]) -> str:
        unpack = unpack_tags if m[1] == "ctags" else unpack_shapes
        return hex(unpack(bits(m[2])))

    packed = source.decode("utf8")
    require(packed.startswith(HEADER), "missing decoder import")
    return PACKED.sub(expand, packed[len(HEADER):]).encode("utf8")


PAGES = "Uniform2754ChainCompactPages"
NS = "Uniform2754.ChainCompact.Page"


def read(name: str, root: Path = ROOT) -> bytes:
    return (root / (name + ".lean")).read_bytes()


def audit_inputs() -> bytes:
    """Use the actual two declarations. The isolated audit needs no pricing lemmas."""
    def part(module: str, start: str, stop: str) -> str:
        src = read("Uniform2754ChainCompact" + module).decode("utf8")
        return src[src.index(start):src.index(stop)]

    return f"""namespace Uniform2754.ChainCompact
notation "ℕ" => Nat
{part("Fields", "def fieldAt ", "theorem fieldAt_eq")}
namespace Page
{part("Pages", "structure Store", "def cap ")}
end Page
end Uniform2754.ChainCompact
""".encode("utf8")


def rename(src: bytes) -> bytes:
    return src.replace(b".Page.Dataset", b".Page.Reference")


def audit_page(b: int) -> bytes:
    fields = ("tags", "protos", "starts", "base", "read", "lookup")
    comparisons = "".join(
        f"theorem {n}_eq : Dataset.B{b}.{n} = Reference.B{b}.{n} := rfl\n"
        f"#print axioms {n}_eq\n" for n in fields)
    if b == 0:
        comparisons += "theorem root_eq : Dataset.root = Reference.root := rfl\n#print axioms root_eq\n"
    return f"""import Base{b}
import Packed{b}

namespace {NS}.CheckB{b}
set_option maxRecDepth 9000
set_option maxHeartbeats 7000000
{comparisons}end {NS}.CheckB{b}
""".encode("utf8")


def audit_index() -> bytes:
    # Retain all definitions and root field lemmas. Only the price theorem
    # needs more of Pages and belongs to the full replay.
    src = read(STORE)
    body = src[src.index(b"namespace "):src.index(b"theorem root_eq")]
    body += f"end {NS}.Dataset\n".encode("utf8")
    imports = "".join(f"import Verify{b}\n" for b in range(11))
    return imports.encode("utf8") + body + rename(body) + f"""
namespace {NS}.CheckIndex
set_option maxHeartbeats 7000000
theorem tags_eq : Dataset.tags = Reference.tags := rfl
theorem shape_eq : Dataset.shape = Reference.shape := rfl
theorem store_eq : Dataset.store = Reference.store := rfl
#print axioms tags_eq
#print axioms shape_eq
#print axioms store_eq
end {NS}.CheckIndex
""".encode("utf8")


def generate(out: Path, isolated: bool) -> list[str]:
    plan = []

    def write(name: str, content: bytes) -> None:
        with (out / (name + ".lean")).open("xb") as f:
            f.write(content)
        plan.append(name)

    write(PACK, read(PACK))
    if isolated:
        write("ArchiveInputs", audit_inputs())
    for i, name in enumerate(PARTS):
        original = read(name)
        packed = encode(original)
        if isolated:
            page = f"import {PAGES}\n".encode("utf8")
            aux = b"import ArchiveInputs\n"
            write(f"Base{i}", rename(original.replace(page, aux)))
            write(f"Packed{i}", packed.replace(page, aux))
            write(f"Verify{i}", audit_page(i))
        else:
            write(name, packed)
    if isolated:
        write("VerifyDirectory", audit_index())
    else:
        write(STORE, read(STORE))
    return plan


def verify(out: Path, isolated: bool) -> None:
    """Re-read the actual files. Never accept an unverified encoder result."""
    require(read(PACK, out) == read(PACK), "decoder mismatch")
    if isolated:
        require(read("ArchiveInputs", out) == audit_inputs(), "input mismatch")
        require(read("VerifyDirectory", out) == audit_index(), "index audit mismatch")
    else:
        require(read(STORE, out) == read(STORE), "directory mismatch")
    before = len(read(STORE))
    after = before + len(read(PACK, out))
    chunks = 0
    for i, name in enumerate(PARTS):
        original = read(name)
        if isolated:
            page = f"import {PAGES}\n".encode("utf8")
            aux = b"import ArchiveInputs\n"
            require(read(f"Base{i}", out) == rename(original.replace(page, aux)), f"bad Base{i}")
            require(read(f"Verify{i}", out) == audit_page(i), f"bad Verify{i}")
            packed = read(f"Packed{i}", out).replace(aux, page)
        else:
            packed = read(name, out)
        require(reconstruct(packed) == original, f"reconstruction failed for {name}")
        before += len(original)
        after += len(packed)
        chunks += len(PACKED.findall(packed.decode("utf8")))
    print(f"Verified {len(PARTS)} pages, {chunks} literals. "
          f"Production LF bytes with directory and decoder: {before} -> {after}, "
          f"saving {before - after}.", flush=True)


def replay(out: Path, plan: list[str], isolated: bool) -> None:
    if sys.platform not in ("linux", "darwin"):
        raise SystemExit("Run the measured replay in the project Linux or macOS environment")
    measure = ROOT.parent / "leanmetrics" / "bin" / "lean"
    threads = int(os.environ.get("UNIFORM_LEAN_THREADS", "4"))
    require(threads > 0, "UNIFORM_LEAN_THREADS must be positive")
    lib = out / "lib"
    lib.mkdir()
    env = os.environ.copy()
    paths = [str(lib)]
    if not isolated:
        paths.append(str(ROOT.parents[3] / ".build"))
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    env["LEAN_METRICS_LOG"] = str(out / "runs.jsonl")
    for i, name in enumerate(plan, 1):
        print(f"Checking {i}/{len(plan)} {name}", flush=True)
        subprocess.run([str(measure), "-j", str(threads), "-DautoImplicit=false",
                        "-R", str(out), "-o", str(lib / (name + ".olean")),
                        str(out / (name + ".lean"))], check=True, env=env)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new or empty overlay directory")
    parser.add_argument("--isolated", action="store_true",
                        help="instead generate standalone Lean comparisons with the original data")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-only", action="store_true",
                      help="check an existing output against the current source")
    mode.add_argument("--check", action="store_true",
                      help="run Lean on generated files in dependency order")
    args = parser.parse_args()
    out = args.out.resolve()
    require(out != ROOT, "use a separate output directory")
    if args.verify_only:
        verify(out, args.isolated)
        return
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        parser.error("--out must be a new or empty directory")
    out.mkdir(parents=True, exist_ok=True)
    plan = generate(out, args.isolated)
    verify(out, args.isolated)
    if args.check:
        replay(out, plan, args.isolated)


if __name__ == "__main__":
    main()
