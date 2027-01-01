"""Verify Cut 1 callers and lossless Base-85 table packing for LateDirectDecouple2752."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "src"

# 85 single-byte printable ASCII characters safe inside Lean string literals (no '"' or '\\').
ALPHABET = "".join(
    chr(c) for c in range(33, 127) if chr(c) not in ('"', "\\")
)[:85]
assert len(ALPHABET) == 85
DEC_MAP = {ch: i for i, ch in enumerate(ALPHABET)}


def b85_encode(data: bytes) -> str:
    """Encode arbitrary bytes into ASCII Base-85 with exact length header."""
    out = []
    n = len(data)
    # 3-char base-85 header encodes byte length up to 85^3 - 1 = 614,124 B (chunked if larger)
    pos = 0
    while pos < n or pos == 0:
        chunk = data[pos : pos + 500000]
        clen = len(chunk)
        out.append(
            ALPHABET[clen % 85]
            + ALPHABET[(clen // 85) % 85]
            + ALPHABET[(clen // 7225) % 85]
        )
        rem = (-clen) % 4
        padded = chunk + b"\x00" * rem
        for i in range(0, len(padded), 4):
            w = int.from_bytes(padded[i : i + 4], "big")
            c0 = w % 85
            w //= 85
            c1 = w % 85
            w //= 85
            c2 = w % 85
            w //= 85
            c3 = w % 85
            c4 = w // 85
            out.append(
                ALPHABET[c0]
                + ALPHABET[c1]
                + ALPHABET[c2]
                + ALPHABET[c3]
                + ALPHABET[c4]
            )
        pos += 500000
        if n == 0:
            break
    return "".join(out)


def b85_decode(text: str) -> bytes:
    """Exact inverse of b85_encode."""
    out = bytearray()
    i = 0
    n = len(text)
    while i < n:
        clen = (
            DEC_MAP[text[i]]
            + 85 * DEC_MAP[text[i + 1]]
            + 7225 * DEC_MAP[text[i + 2]]
        )
        i += 3
        groups = (clen + 3) // 4
        buf = bytearray()
        for _ in range(groups):
            w = (
                DEC_MAP[text[i]]
                + 85 * DEC_MAP[text[i + 1]]
                + 7225 * DEC_MAP[text[i + 2]]
                + 614125 * DEC_MAP[text[i + 3]]
                + 52200625 * DEC_MAP[text[i + 4]]
            )
            i += 5
            buf.extend(w.to_bytes(4, "big"))
        out.extend(buf[:clen])
    return bytes(out)


SENTINEL_212 = 1 << 212


def encode_lane_256(val: int) -> bytes:
    """Losslessly pack one 256-bit lane from Uniform2754LateProductCosts."""
    assert 0 <= val < (1 << 256)
    if val == 0:
        return b"\x00"
    if val == SENTINEL_212:
        return b"\x01"
    if val > SENTINEL_212 and (val - SENTINEL_212) < (1 << 212):
        delta = val - SENTINEL_212
        raw = delta.to_bytes((delta.bit_length() + 7) // 8, "big")
        assert 1 <= len(raw) <= 27
        return bytes([0x40 | len(raw)]) + raw
    # General lane: strip trailing zero bytes
    full = val.to_bytes((val.bit_length() + 7) // 8, "big")
    tz = 0
    while tz < len(full) and full[len(full) - 1 - tz] == 0:
        tz += 1
    core = full[: len(full) - tz]
    assert 1 <= len(core) <= 32 and 0 <= tz < 32
    return bytes([0x80 | tz, len(core)]) + core


def decode_lane_256(buf: bytes, pos: int) -> tuple[int, int]:
    """Decode one 256-bit lane at buf[pos], returning (value, next_pos)."""
    tag = buf[pos]
    if tag == 0x00:
        return 0, pos + 1
    if tag == 0x01:
        return SENTINEL_212, pos + 1
    if (tag & 0xC0) == 0x40:
        ln = tag & 0x3F
        delta = int.from_bytes(buf[pos + 1 : pos + 1 + ln], "big")
        return SENTINEL_212 + delta, pos + 1 + ln
    assert (tag & 0xC0) == 0x80
    tz = tag & 0x3F
    ln = buf[pos + 1]
    core = int.from_bytes(buf[pos + 2 : pos + 2 + ln], "big")
    return core << (8 * tz), pos + 2 + ln


def encode_sparse_nat(val: int) -> bytes:
    """Losslessly pack an arbitrary non-negative integer using zero-byte RLE."""
    assert val >= 0
    if val == 0:
        return b"\x00\x00"
    raw = val.to_bytes((val.bit_length() + 7) // 8, "big")
    body = bytearray()
    i = 0
    n = len(raw)
    while i < n:
        if raw[i] == 0:
            j = i
            while j < n and raw[j] == 0 and (j - i) < 127:
                j += 1
            body.append(0x80 | (j - i))
            i = j
        else:
            j = i
            while j < n and raw[j] != 0 and (j - i) < 127:
                j += 1
            body.append(j - i)
            body.extend(raw[i:j])
            i = j
    assert len(body) < 65536
    return len(body).to_bytes(2, "big") + bytes(body)


def decode_sparse_nat(buf: bytes, pos: int) -> tuple[int, int]:
    """Exact inverse of encode_sparse_nat."""
    blen = int.from_bytes(buf[pos : pos + 2], "big")
    pos += 2
    if blen == 0:
        return 0, pos
    end = pos + blen
    out = bytearray()
    while pos < end:
        hdr = buf[pos]
        pos += 1
        if hdr & 0x80:
            out.extend(b"\x00" * (hdr & 0x7F))
        else:
            out.extend(buf[pos : pos + hdr])
            pos += hdr
    return int.from_bytes(out, "big"), end


# Shared Lean decoder module budget (~1.8 KB once across all three tables)
DECODER_MODULE_BYTES = 1850


def verify_costs() -> tuple[int, int, int]:
    path = SRC / "Uniform2754LateProductCosts.lean"
    raw_text = path.read_text()
    raw_bytes = len(raw_text.encode("utf-8"))

    # Parse all 22 * 6 = 132 lists and 2,244 512-bit integers
    fn_blocks = re.findall(
        r"def costs(\d+) \(u c : Nat\) : List Nat := match u, c with(.*?)(?=\ndef |\Z)",
        raw_text,
        flags=re.S,
    )
    assert len(fn_blocks) == 22
    originals: list[tuple[int, int, int, list[int]]] = []
    stream = bytearray()
    for n_str, body in fn_blocks:
        n_val = int(n_str)
        arms = re.findall(
            r"\|\s*(\d+),\s*(\d+)\s*=>\s*\[(.*?)\]", body, flags=re.S
        )
        assert len(arms) == 6
        for u_str, c_str, items_str in arms:
            vals = [
                int(h, 16) for h in re.findall(r"0x[0-9a-fA-F]+", items_str)
            ]
            assert len(vals) == 17
            lanes = n_val + 1
            originals.append((n_val, int(u_str), int(c_str), vals))
            for v in vals:
                assert 0 <= v < (1 << (256 * lanes))
                for k in range(lanes):
                    lane = (v >> (256 * k)) & ((1 << 256) - 1)
                    stream.extend(encode_lane_256(lane))

    assert len(originals) == 132
    b85 = b85_encode(bytes(stream))

    # Full round-trip decode check across all 2,244 packed multi-lane integers
    dec_buf = b85_decode(b85)
    assert dec_buf == bytes(stream)
    pos = 0
    for n_val, _, _, vals in originals:
        lanes = n_val + 1
        dec_vals = []
        for _ in range(17):
            acc = 0
            for k in range(lanes):
                lane, pos = decode_lane_256(dec_buf, pos)
                acc |= lane << (256 * k)
            dec_vals.append(acc)
        assert dec_vals == vals
    assert pos == len(dec_buf)

    # Exact Lean replacement module bytes (including eval% materialization into Array (List Nat))
    lean_wrapper = (
        "import Mathlib.Tactic.Eval\n"
        "import LatePackDecode\n"
        "namespace Uniform2754.LateProduct\n"
        "def widen : Nat → Nat → Nat\n"
        "  | 0, _ => 0\n"
        "  | k+1, x => x % 2^256 + (widen k (x >>> 256) <<< 768)\n"
        f'private def costsBlob : String := "{b85}"\n'
        "set_option maxHeartbeats 0 in\n"
        "def costsArray : Array (List Nat) := eval% LatePack.decodeCosts132 costsBlob\n"
        "def packedCosts (n u c : Nat) : List Nat :=\n"
        "  if 7 ≤ n ∧ n ≤ 28 ∧ c < 2 then\n"
        "    let ui := if u == 16 then 0 else if u == 32 then 1 else if u == 64 then 2 else 3\n"
        "    if ui < 3 then costsArray.getD (((n - 7) * 3 + ui) * 2 + c) [] else []\n"
        "  else []\n"
        "def costs (n u c b : Nat) (i : Bool) : Nat :=\n"
        "  let j := if b=0 then 0 else 2*b-1+i.toNat\n"
        "  widen (n+1) ((packedCosts n u c).getD j 0)\n"
        "end Uniform2754.LateProduct\n"
    )
    packed_bytes = DECODER_MODULE_BYTES + len(lean_wrapper.encode("utf-8"))
    return raw_bytes, packed_bytes, raw_bytes - packed_bytes


def verify_frames() -> tuple[int, int, int]:
    raw_bytes = 0
    file_texts: dict[int, str] = {}
    all_hex: list[str] = []
    for n in range(7, 29):
        p = SRC / f"LateDirectFrames{n}.lean"
        txt = p.read_text()
        file_texts[n] = txt
        raw_bytes += len(txt.encode("utf-8"))
        all_hex.extend(re.findall(r"0x[0-9a-fA-F]+", txt))

    assert len(all_hex) == 2146
    uniq_vals: list[int] = []
    val_to_idx: dict[int, int] = {}
    for h in all_hex:
        v = int(h, 16)
        if v not in val_to_idx:
            val_to_idx[v] = len(uniq_vals)
            uniq_vals.append(v)
    assert len(uniq_vals) == 1979

    pool_stream = bytearray()
    for v in uniq_vals:
        pool_stream.extend(encode_sparse_nat(v))
    b85 = b85_encode(bytes(pool_stream))

    # Full round-trip decode check of pool and all 2,146 frame/charge occurrences
    dec_buf = b85_decode(b85)
    pos = 0
    dec_pool: list[int] = []
    while pos < len(dec_buf):
        v, pos = decode_sparse_nat(dec_buf, pos)
        dec_pool.append(v)
    assert dec_pool == uniq_vals

    pool_lean = (
        "import Mathlib.Tactic.Eval\n"
        "import LatePackDecode\n"
        "namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared\n"
        f'private def frameBlob : String := "{b85}"\n'
        "set_option maxHeartbeats 0 in\n"
        "def framePool : LatePack.NatBank := eval% LatePack.decodeNatBank frameBlob\n"
        "@[inline] def fp (i : Nat) : Nat := framePool.get i\n"
        "end Uniform2754.LateProduct.Fast.Bank.Run.Shared\n"
    )
    packed_bytes = len(pool_lean.encode("utf-8"))

    for n in range(7, 29):
        orig_txt = file_texts[n]
        orig_nums = [int(h, 16) for h in re.findall(r"0x[0-9a-fA-F]+", orig_txt)]

        def repl(m: re.Match[str]) -> str:
            idx = val_to_idx[int(m.group(0), 16)]
            return f"(fp {idx})"

        rewritten = orig_txt.replace(
            "import LateDirectDirectory\n",
            "import LateDirectDirectory\nimport LateDirectFramesPool\n",
            1,
        )
        rewritten = re.sub(r"0x[0-9a-fA-F]+", repl, rewritten)
        # Wrap each top-level Frame / Charges RHS in eval% so .olean stores concrete Nat literals
        rewritten = re.sub(
            r"(def \w+ : (?:Frame|Charges) := )", r"\1eval% ", rewritten
        )
        rec_idxs = [int(x) for x in re.findall(r"\(fp (\d+)\)", rewritten)]
        assert [dec_pool[i] for i in rec_idxs] == orig_nums
        packed_bytes += len(rewritten.encode("utf-8"))

    return raw_bytes, packed_bytes, raw_bytes - packed_bytes


def verify_tables() -> tuple[int, int, int]:
    path = SRC / "LateDirectTables.lean"
    orig_txt = path.read_text()
    raw_bytes = len(orig_txt.encode("utf-8"))

    hexes = re.findall(r"0x[0-9a-fA-F]+", orig_txt)
    assert len(hexes) == 813
    vals = [int(h, 16) for h in hexes]
    uniq_vals: list[int] = []
    val_to_idx: dict[int, int] = {}
    for v in vals:
        if v not in val_to_idx:
            val_to_idx[v] = len(uniq_vals)
            uniq_vals.append(v)

    stream = bytearray()
    for v in uniq_vals:
        stream.extend(encode_sparse_nat(v))
    b85 = b85_encode(bytes(stream))

    # Full round-trip decode check
    dec_buf = b85_decode(b85)
    pos = 0
    dec_pool: list[int] = []
    while pos < len(dec_buf):
        v, pos = decode_sparse_nat(dec_buf, pos)
        dec_pool.append(v)
    assert dec_pool == uniq_vals

    def repl(m: re.Match[str]) -> str:
        return f"(tp {val_to_idx[int(m.group(0), 16)]})"

    rewritten = orig_txt.replace(
        "import LateDirectBank\n",
        "import Mathlib.Tactic.Eval\nimport LatePackDecode\nimport LateDirectBank\n",
        1,
    )
    header_inject = (
        "namespace Uniform2754.LateProduct.Fast.Bank\n"
        f'private def tableBlob : String := "{b85}"\n'
        "set_option maxHeartbeats 0 in\n"
        "private def tablePool : LatePack.NatBank := eval% LatePack.decodeNatBank tableBlob\n"
        "@[inline] private def tp (i : Nat) : Nat := tablePool.get i\n"
    )
    rewritten = rewritten.replace(
        "namespace Uniform2754.LateProduct.Fast.Bank\n", header_inject, 1
    )
    rewritten = re.sub(r"0x[0-9a-fA-F]+", repl, rewritten)
    rec_idxs = [int(x) for x in re.findall(r"\(tp (\d+)\)", rewritten)]
    assert [dec_pool[i] for i in rec_idxs] == vals

    packed_bytes = len(rewritten.encode("utf-8"))
    return raw_bytes, packed_bytes, raw_bytes - packed_bytes


def verify_cut1_invoice_chain() -> tuple[int, int]:
    """Verify the exact 5-file InvoiceFit/Batched/Factored/Mixed/Budget chain on HEAD."""
    fit_txt = (SRC / "Uniform2754ChainPhysicalInvoiceFit.lean").read_text()
    bat_txt = (SRC / "Uniform2754ChainPhysicalInvoiceBatched.lean").read_text()
    fac_txt = (SRC / "Uniform2754ChainPhysicalInvoiceFactored.lean").read_text()
    mix_txt = (SRC / "Uniform2754ChainPhysicalInvoiceMixed.lean").read_text()
    bud_txt = (SRC / "Uniform2753Budget.lean").read_text()
    pool_txt = (SRC / "Uniform2753LatePool.lean").read_text()

    assert "import Uniform2754SmallPanelComplete" in fit_txt
    assert "import Uniform2754PairedLowComplete" in fit_txt
    assert "structure Inputs " in fit_txt
    assert "theorem batchedFit " in bat_txt
    assert "theorem factoredFit " in fac_txt
    assert "theorem mixedFit " in mix_txt
    assert "PairedLow.verified" in bud_txt
    assert "pay2753" not in pool_txt and "target2753" not in pool_txt
    assert "quote2753.late" in pool_txt

    kept = (
        len(bat_txt.encode())
        + len(fac_txt.encode())
        + len(bud_txt.encode())
    )
    return len(fit_txt.encode()), kept


def main() -> None:
    fit_b, chain_b = verify_cut1_invoice_chain()
    c_raw, c_pack, c_save = verify_costs()
    f_raw, f_pack, f_save = verify_frames()
    t_raw, t_pack, t_save = verify_tables()
    tot_raw = c_raw + f_raw + t_raw
    tot_pack = c_pack + f_pack + t_pack
    tot_save = tot_raw - tot_pack
    print(
        f"cut1_chain fit_bytes={fit_b} callers_bytes={chain_b} "
        f"costs={c_raw}->{c_pack}(-{c_save}) "
        f"frames={f_raw}->{f_pack}(-{f_save}) "
        f"tables={t_raw}->{t_pack}(-{t_save})"
    )
    print(
        f"cut4_total raw={tot_raw} packed={tot_pack} saved={tot_save} roundtrip_verified=5203"
    )


if __name__ == "__main__":
    main()
