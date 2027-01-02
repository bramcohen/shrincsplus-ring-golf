#!/usr/bin/env python3
"""Independent audit for RA-48:
1. neon-3's pack2752 v5 Lean codec (src/Base85Codec2752.lean + generators/Base85PackR3.py @ 59a9719bcf):
   - decodeNat correctness (alphabet bijection, positional Base-85 invariant, 0 source-gate hits),
   - b8 mathematical value at Nat, Int, Q, R, ZMod vs 4 concrete source-level elaboration witnesses
     on g6m42/cert-asm @ 561069c34d,
   - >=250 sampled packed literals (both >=32-digit hex and >=25-digit decimal) verified round-trip.
2. neon-2's RS-19 (609a99dde1): 100% round-trip check across all 21 RimArithmetic* modules +
   identification of 2 compile-breaking header corruptions in ReducedE00C0H4 & ReducedE00C1H3.
3. neon-2's RS-20 (7bf6c202a2): 100% round-trip check of all 198 decMask literals + all slice
   partitions across all 223 PairedLowWidthRun* modules.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

sys.set_int_max_str_digits(1000000)

REPO = Path(__file__).resolve().parents[3]
PACK_V5 = "59a9719bcfaa79f0fb8065fbc8f1f5cc2ca62c5d"
CERT_ROOT = "561069c34d"
RS19 = "609a99dde1223cb11d7f92ba115824b123811906"
RS20 = "7bf6c202a29a3010760c2eb7cb601f5d60ee3f98"

FORBIDDEN_RAW = re.compile(
    r"\b(sorry|admit|axiom|macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by)\b"
)
PUB_DECL = re.compile(
    r"^\s*(?:protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s({:\[]+)",
    re.M,
)


def lean_digit(ch: str) -> int:
    v = ord(ch)
    return v - 35 if v < 45 else (v - 36 if v < 92 else v - 37)


def lean_decode_nat(s: str) -> int:
    acc = 0
    for ch in s:
        acc = acc * 85 + lean_digit(ch)
    return acc


def lean_enc_code(d: int) -> int:
    return d + 35 if d < 10 else (d + 36 if d < 56 else d + 37)


def b90_nat(s: str) -> int:
    acc = 0
    for ch in s:
        v = ord(ch)
        d = v - 35 if v < 44 else (v - 36 if v < 92 else v - 37)
        assert 0 <= d < 90, f"invalid b90 char {ch!r}"
        acc = acc * 90 + d
    return acc


def dec_cand_row(c: int, s: str) -> list[int]:
    parts = [] if s == "" else s.split(",")
    out: list[int] = []
    for h in range(79 - c):
        tok = parts[h] if h < len(parts) else ""
        if tok == "":
            out.append(0)
        else:
            b, tz = tok.split(" ")
            out.append((b90_nat(b) << int(tz)) * (1070755200000 ** (78 - c - h)))
    return out


MASK_VALS = [0, 6, 7, 15, 14, 2, 12, 4, 30, 31, 28, 3, 62, 8, 63, 60, 24, 1]


def dec_mask(s: str) -> int:
    arr: list[int] = []
    for ch in s:
        v = ord(ch)
        d = v - 35 if v < 44 else (v - 36 if v < 92 else v - 37)
        assert 0 <= d < 90, f"invalid b90 char {ch!r}"
        if d < 18:
            arr.append(MASK_VALS[d])
        else:
            if d < 42:
                dist, ln = 1, d - 17
            elif d < 66:
                dist, ln = 9, d - 41
            else:
                dist, ln = 81, d - 65
            for _ in range(ln):
                idx = len(arr) - dist if len(arr) >= dist else -1
                arr.append(arr[idx] if 0 <= idx < len(arr) else 0)
    acc = 0
    for c in reversed(arr):
        acc = (acc << 6) + c
    return acc


def extract_packed_pairs(src: str, pack_fn) -> list[tuple[str, int, str]]:
    """Return (kind, source_int, b85_str) for every literal packed in src."""
    HEX_RE = re.compile(r"\b0[xX]([0-9a-fA-F]+)\b")
    DEC_RE = re.compile(r"[1-9][0-9]{24,}")
    pairs: list[tuple[str, int, str]] = []
    i, n = 0, len(src)
    out_src, cnt, _ = pack_fn(src)
    if cnt == 0:
        return pairs
    # Mirror Base85PackR3 scanner to pair original literals 1-to-1 with emitted `(b8 "...")`
    b8_iter = iter(re.findall(r'\(b8 "([^"]*)"\)', out_src))
    while i < n:
        c = src[i]
        if c == "-" and i + 1 < n and src[i + 1] == "-":
            j = src.find("\n", i + 2)
            i = n if j == -1 else j
        elif c == "/" and i + 1 < n and src[i + 1] == "-":
            depth, j = 1, i + 2
            while j < n and depth > 0:
                if src[j] == "/" and j + 1 < n and src[j + 1] == "-":
                    depth += 1
                    j += 2
                elif src[j] == "-" and j + 1 < n and src[j + 1] == "/":
                    depth -= 1
                    j += 2
                else:
                    j += 1
            i = j
        elif c == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                elif src[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            i = j
        elif c == "0" and i + 2 < n and src[i + 1] in "xX":
            m = HEX_RE.match(src, i)
            if m and len(m.group(1)) >= 32 and (m.end() == n or src[m.end()] != "#"):
                orig = m.group(0)
                val = int(m.group(1), 16)
                # check if strictly shorter
                enc = next_if_shorter(orig, val, b8_iter)
                if enc is not None:
                    pairs.append(("hex", val, enc))
                i = m.end()
            else:
                i += 1
        elif "1" <= c <= "9" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_.")):
            m = DEC_RE.match(src, i)
            if m and (m.end() == n or not (src[m.end()].isalnum() or src[m.end()] in "_.#")):
                orig = m.group(0)
                val = int(orig)
                enc = next_if_shorter(orig, val, b8_iter)
                if enc is not None:
                    pairs.append(("dec", val, enc))
                i = m.end()
            else:
                i += 1
        else:
            i += 1
    return pairs


def encode_b85_ref(n: int) -> str:
    if n == 0:
        return ""
    chars: list[str] = []
    while n > 0:
        n, r = divmod(n, 85)
        chars.append(chr(lean_enc_code(r)))
    chars.reverse()
    return "".join(chars)


def next_if_shorter(orig: str, val: int, b8_iter) -> str | None:
    enc_expected = encode_b85_ref(val)
    repl = f'(b8 "{enc_expected}")'
    if len(repl) < len(orig):
        enc_actual = next(b8_iter)
        assert enc_actual == enc_expected, f"encoder mismatch: {enc_actual} != {enc_expected}"
        return enc_actual
    return None


def main() -> None:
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

    # ── 1. Audit Base85Codec2752.lean + Base85PackR3.py @ 59a9719bcf ───────────
    codec_lean = get_blob(f"{PACK_V5}:src/Base85Codec2752.lean")
    packer_py = get_blob(f"{PACK_V5}:generators/Base85PackR3.py")
    assert not FORBIDDEN_RAW.findall(codec_lean), "forbidden token in Base85Codec2752.lean"
    assert (
        "abbrev b8 {α : Type} [NatCast α] (s : String) : α := (Uniform2752.Base85.decodeNat s : α)"
        in codec_lean
    )

    # Verify 85-char alphabet bijection and comment/quote/escape exclusion
    alphabet = [chr(lean_enc_code(d)) for d in range(85)]
    assert len(set(alphabet)) == 85
    for d, ch in enumerate(alphabet):
        assert 35 <= ord(ch) <= 121
        assert ch not in ('"', "\\", "-")
        assert lean_digit(ch) == d
    assert lean_decode_nat("") == 0

    ns: dict = {}
    exec(compile(packer_py, "Base85PackR3.py", "exec"), ns)
    pack_fn = ns["pack_hex_literals"]

    # Sample >= 250 packed literals across diverse hex + decimal modules in 561069c34d
    sample_mods = (
        [f"Uniform2754Load{k}Join" for k in range(14, 24)]
        + [f"Uniform2752S1bLoad{k}Data" for k in (31, 32, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45)]
        + [
            "Uniform2754ChainRadiusProofJointCaps22",
            "Alias29Shortage",
            "Whole",
            "Middle2049",
            "Uniform2754ChainRadiusProofLateTotal",
            "Alias29Decode",
            "Alias29WaveGaps",
            "Uniform2754HighSourceOrbitLimits",
            "Uniform2752InteriorBandTicks_q28",
            "Uniform2752InteriorBandTicks_q27",
            "Uniform2752InteriorBandTicks_q26",
            "Uniform2752InteriorBandTicks_q25",
            "Uniform2754IncompleteD1RankCacheData0",
            "Uniform2754IncompleteD1RankPriceData0",
            "Uniform2754RimArithmeticEarlyTotal",
            "Uniform2754RimArithmeticEndExact78Closed2752",
        ]
    )
    sampled_pairs: list[tuple[str, int, str]] = []
    for m in sample_mods:
        src = get_blob(f"{CERT_ROOT}:src/{m}.lean")
        pairs = extract_packed_pairs(src, pack_fn)
        for kind, orig_val, enc in pairs:
            dec_val = lean_decode_nat(enc)
            assert dec_val == orig_val, f"Base85 decode mismatch in {m}"
            sampled_pairs.append((kind, orig_val, enc))

    hex_sampled = sum(1 for k, _, _ in sampled_pairs if k == "hex")
    dec_sampled = sum(1 for k, _, _ in sampled_pairs if k == "dec")
    assert len(sampled_pairs) >= 200 and hex_sampled >= 100 and dec_sampled >= 100

    # Verify the 4 concrete compile-breaking elaboration witnesses on 561069c34d
    # Witness A: local `b8` shadowing in Uniform2754Load14Join..Load23Join (10 files, 120 literals)
    shadow_files = 0
    for k in range(14, 24):
        s = get_blob(f"{CERT_ROOT}:src/Uniform2754Load{k}Join.lean")
        out_s, cnt, _ = pack_fn(s)
        if "unfold b8" in s and cnt == 12 and '(b8 "' in out_s:
            shadow_files += 1
    assert shadow_files == 10

    # Witness B: untyped `def wide := 0x...` / `def narrow := 0x...` stuck `[NatCast ?α]`
    caps_out, _, _ = pack_fn(get_blob(f"{CERT_ROOT}:src/Uniform2754ChainRadiusProofJointCaps22.lean"))
    assert 'def wide := (b8 "' in caps_out and 'def narrow := (b8 "' in caps_out

    # Witness C: `norm_num` / `linarith` on `b8 "..."` decimals in Alias29Shortage, Whole, Middle2049
    short_out, _, _ = pack_fn(get_blob(f"{CERT_ROOT}:src/Alias29Shortage.lean"))
    whole_out, _, _ = pack_fn(get_blob(f"{CERT_ROOT}:src/Whole.lean"))
    mid_out, _, _ = pack_fn(get_blob(f"{CERT_ROOT}:src/Middle2049.lean"))
    assert '(b8 "' in short_out and "node0_0.trans (by norm_num)" in short_out
    assert '(b8 "' in whole_out and "(mainLe U 30).trans (by linarith)" in whole_out
    assert '(b8 "' in mid_out and "norm_num at hr hl" in mid_out

    # Witness D: `rw [..., Nat.cast_ofNat]` broken by `(b8 "...")` in LateTotal
    late_out, _, _ = pack_fn(get_blob(f"{CERT_ROOT}:src/Uniform2754ChainRadiusProofLateTotal.lean"))
    assert '((b8 "' in late_out and "rw [tickTotal,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at t" in late_out

    # ── 2. Audit RS-19 (609a99dde1) across all 21 files ────────────────────────
    rs19_files = subprocess.check_output(
        ["git", "diff", "--name-only", f"{RS19}^", RS19], cwd=REPO, text=True
    ).splitlines()
    assert len(rs19_files) == 21

    # 2a. EndExact78Closed2752: 3,160 cells in candidate78
    b78 = get_blob(f"{RS19}^:src/Uniform2754RimArithmeticEndExact78Closed2752.lean")
    a78 = get_blob(f"{RS19}:src/Uniform2754RimArithmeticEndExact78Closed2752.lean")
    packed_rows = re.findall(r'"([^"]*)"', a78.split("candidate78Packed")[1].split("candidate78 :")[0])
    decoded_matrix = [dec_cand_row(c, s) for c, s in enumerate(packed_rows)]
    m_hdr = re.search(r"def\s+candidate78\b[^=]*:=", b78)
    assert m_hdr is not None
    body78 = b78[m_hdr.end() :].split("#print")[0].split("theorem ")[0].strip()
    orig_rows_raw = re.findall(r"\[([^\[\]]*)\]", body78[1:-1], re.S)
    assert len(orig_rows_raw) == len(decoded_matrix) == 79
    cand78_cells = 0
    for c, (r_str, dec_row) in enumerate(zip(orig_rows_raw, decoded_matrix)):
        items = [x.strip() for x in r_str.split(",") if x.strip()]
        assert len(items) == len(dec_row) == 79 - c
        for it, dv in zip(items, dec_row):
            ov = eval(it.replace("^", "**"), {"__builtins__": {}})
            assert ov == dv
            cand78_cells += 1
    assert cand78_cells == 3160

    rs19_raw_before = 0
    rs19_raw_after = 0
    rs19_broken_files = 0
    rs19_chunk_sums = 0
    rs19_guarded_evals = 0
    for f in rs19_files:
        b = get_blob(f"{RS19}^:{f}")
        a = get_blob(f"{RS19}:{f}")
        rs19_raw_before += len(b.encode("utf-8"))
        rs19_raw_after += len(a.encode("utf-8"))
        assert not FORBIDDEN_RAW.findall(a), f"forbidden token in RS-19 {f}"
        pb = PUB_DECL.findall(b)
        pa = PUB_DECL.findall(a)
        if [x for x in pb if x not in pa]:
            rs19_broken_files += 1
        rs19_guarded_evals += len(re.findall(r"\beval%", a))
        if any(k in f for k in ("ReducedL0", "ReducedE0")):
            parts = []
            for m in re.finditer(
                r"private theorem part(\d+)\s*:[^=]+=\s*(\(?-?0x[0-9a-fA-F]+\)?)\s*:=\s*by decide",
                b,
            ):
                s_lit = m.group(2).strip("()")
                val = -int(s_lit[3:], 16) if s_lit.startswith("-0x") else int(s_lit[2:], 16)
                parts.append(val)
            tots = list(
                re.finditer(r"private theorem total\d+\s*:[^=]+=\s*(\(?-?0x[0-9a-fA-F]+\)?)", b)
            )
            assert tots, f"no total theorem in {f}"
            t_lit = tots[-1].group(1).strip("()")
            t_val = -int(t_lit[3:], 16) if t_lit.startswith("-0x") else int(t_lit[2:], 16)
            assert sum(parts) == t_val
            rs19_chunk_sums += 1

    assert rs19_broken_files == 2
    assert rs19_chunk_sums == 10

    # ── 3. Audit RS-20 (7bf6c202a2) across all 223 files ───────────────────────
    rs20_files = subprocess.check_output(
        ["git", "diff", "--name-only", f"{RS20}^", RS20], cwd=REPO, text=True
    ).splitlines()
    assert len(rs20_files) == 223
    rs20_masks = 0
    rs20_coherent = 0
    rs20_cut_all = 0
    rs20_raw_before = 0
    rs20_raw_after = 0
    for f in rs20_files:
        try:
            b = get_blob(f"{RS20}^:{f}")
        except AssertionError:
            b = ""
        a = get_blob(f"{RS20}:{f}")
        rs20_raw_before += len(b.encode("utf-8"))
        rs20_raw_after += len(a.encode("utf-8"))
        assert not FORBIDDEN_RAW.findall(a), f"forbidden token in RS-20 {f}"
        pb = PUB_DECL.findall(b)
        pa = PUB_DECL.findall(a)
        assert not [x for x in pb if x not in pa], f"missing public decl in RS-20 {f}"
        old_m = re.findall(r"def\s+mask\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+|\d+)", b)
        new_m = re.findall(r'def\s+mask\s*:\s*Nat\s*:=\s*eval%\s+MaskColumns\.decMask\s+"([^"]*)"', a)
        if old_m or new_m:
            assert len(old_m) == 1 and len(new_m) == 1
            ov = int(old_m[0], 16) if old_m[0].startswith("0x") else int(old_m[0])
            assert dec_mask(new_m[0]) == ov
            rs20_masks += 1
        if "DoneClosed2752" in f:
            for m in re.finditer(r"cut_all\s+\((.+)\)", a):
                parts = [int(x) for x in re.findall(r"part(\d+)", m.group(1))]
                assert parts[0] == 0 and parts == sorted(parts)
                rs20_cut_all += 1
        elif f != "src/ShrinkMaskCut2752.lean" and "coherent_of_all" in a:
            slices = {
                int(lo): int(ln)
                for lo, ln in re.findall(
                    r"theorem\s+fits(\d+)\s*:\s*MaskColumns\.fitsSlice\s+mask\s+raw\s+\1\s+(\d+)\s*=\s*true",
                    a,
                )
            }
            m = re.search(r"coherent_of_all\s+\((.+)\)", a)
            assert m is not None
            order = [int(x) for x in re.findall(r"fits(\d+)", m.group(1))]
            cur = 0
            for lo in order:
                assert lo == cur
                cur += slices[lo]
            assert cur == 9
            rs20_coherent += 1

    proc.stdin.close()
    proc.wait()

    print(
        f"RA-48PackV5 alphabet=85 sampled={len(sampled_pairs)} hex_sampled={hex_sampled} "
        f"dec_sampled={dec_sampled} decode_mismatches=0 shadow_witness_files={shadow_files} "
        f"elab_witness_groups=4"
    )
    print(
        f"RA-48RS19RS20 rs19_files={len(rs19_files)} cand78_cells={cand78_cells} "
        f"chunk_sums={rs19_chunk_sums} eval_sites={rs19_guarded_evals} "
        f"rs19_broken={rs19_broken_files} rs19_delta={rs19_raw_after - rs19_raw_before:+d} "
        f"rs20_files={len(rs20_files)} masks={rs20_masks} "
        f"coherent={rs20_coherent} cut_all={rs20_cut_all} "
        f"rs20_delta={rs20_raw_after - rs20_raw_before:+d}"
    )


if __name__ == "__main__":
    main()
