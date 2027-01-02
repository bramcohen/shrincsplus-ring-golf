#!/usr/bin/env python3
"""Independent audit of neon-2's RS-26 (c3481750cc, RA-49):
100% round-trip verification of all 9 decZ6 6-bit+zRLE packed literals across
Uniform2754IncompleteD1Rank{Cache,Price,Run}Data* (8 touched files).
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

sys.set_int_max_str_digits(1000000)

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "generators"))
import Base85PackR3 as r3  # noqa: E402
import MinSyntaxR1 as r1  # noqa: E402

RS26 = "c3481750ccbf0c2496076c51705184f5300f7730"
FORBIDDEN_RAW = re.compile(
    r"\b(sorry|admit|axiom|macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by)\b"
)
PUB_DECL = re.compile(
    r"^\s*(?:protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s({:\[]+)",
    re.M,
)


def dec_z6(s: str) -> int:
    acc = 0
    shift = 0
    for ch in s:
        v = ord(ch)
        assert (35 <= v <= 43) or (45 <= v <= 91) or (93 <= v <= 126), f"bad b90 char {ch!r}"
        d = v - 35 if v < 44 else (v - 36 if v < 92 else v - 37)
        assert 0 <= d < 90
        if d < 64:
            acc += d << shift
            shift += 6
        else:
            shift += 6 * (d - 62)
    return acc


def main() -> None:
    files = subprocess.check_output(
        ["git", "diff", "--name-only", f"{RS26}^", RS26], cwd=REPO, text=True
    ).splitlines()
    assert len(files) == 8

    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        cwd=REPO,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None

    def get_blob(spec: str) -> str:
        proc.stdin.write((spec + "\n").encode("utf-8"))
        proc.stdin.flush()
        hdr = proc.stdout.readline().decode("utf-8").strip().split()
        assert len(hdr) >= 3 and hdr[1] == "blob", f"missing blob {spec}: {hdr}"
        size = int(hdr[2])
        raw = proc.stdout.read(size)
        proc.stdout.read(1)
        return raw.decode("utf-8")

    raw_before = 0
    raw_after = 0
    s2_r3r1_before = 0
    s2_r3r1_after = 0
    defs_verified = 0
    total_hex_bits = 0

    for f in files:
        b = get_blob(f"{RS26}^:{f}")
        a = get_blob(f"{RS26}:{f}")
        raw_before += len(b.encode("utf-8"))
        raw_after += len(a.encode("utf-8"))

        b_r3, _, _ = r3.pack_hex_literals(b)
        a_r3, _, _ = r3.pack_hex_literals(a)
        s2_r3r1_before += len(r1.minify_source(b_r3, {}).encode("utf-8"))
        s2_r3r1_after += len(r1.minify_source(a_r3, {}).encode("utf-8"))

        assert not FORBIDDEN_RAW.findall(a), f"forbidden token in {f}"
        pb = PUB_DECL.findall(b)
        pa = PUB_DECL.findall(a)
        if f.endswith("Expand.lean"):
            assert [x for x in pa if x not in pb] == [("def", "decZ6")]
            assert not [x for x in pb if x not in pa]
            continue

        assert pb == pa, f"public decl mismatch in {f}: {pb} vs {pa}"
        old_defs = dict(re.findall(r"def\s+(\w+)\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+)", b))
        new_defs = dict(re.findall(r'def\s+(\w+)\s*:\s*Nat\s*:=\s*eval%\s+decZ6\s+"([^"]*)"', a))
        assert set(old_defs.keys()) == set(new_defs.keys()) and len(old_defs) > 0
        for name, hex_lit in old_defs.items():
            ov = int(hex_lit, 16)
            nv = dec_z6(new_defs[name])
            assert ov == nv, f"round-trip mismatch in {f}:{name}"
            defs_verified += 1
            total_hex_bits += ov.bit_length()

    proc.stdin.close()
    proc.wait()

    assert defs_verified == 9
    print(
        f"RA-49RS26 files={len(files)} data_files=7 defs_verified={defs_verified} "
        f"total_bits={total_hex_bits} mismatches=0 forbidden_hits=0"
    )
    print(
        f"RA-49Bytes raw_before={raw_before} raw_after={raw_after} "
        f"raw_delta={raw_after - raw_before:+d} "
        f"s2_r3r1_before={s2_r3r1_before} s2_r3r1_after={s2_r3r1_after} "
        f"s2_r3r1_delta={s2_r3r1_after - s2_r3r1_before:+d}"
    )


if __name__ == "__main__":
    main()
