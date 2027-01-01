"""Verify constructive eval% and lossless Base-85 compaction of base-closure tables (B6)."""

from pathlib import Path
import re
import sys

SCRIPTS_DIR = Path(__file__).resolve().parent
ROOT = SCRIPTS_DIR.parents[2]
SRC = ROOT / "src"

sys.path.insert(0, str(SCRIPTS_DIR))
import Uniform2754WorkerThreeProductLinear as L  # noqa: E402
from Uniform2754WorkerThreeProductPairs import cells  # noqa: E402
import Uniform2754WorkerThreeProductScalar as S  # noqa: E402

ALPHABET = "".join(
    chr(c) for c in range(33, 127) if chr(c) not in ('"', "\\")
)[:85]
assert len(ALPHABET) == 85
DEC_MAP = {ch: i for i, ch in enumerate(ALPHABET)}


def b85_encode(data: bytes) -> str:
    out = []
    n = len(data)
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


def encode_sparse_nat(val: int) -> bytes:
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


def verify_b6_1_cell_defs() -> tuple[int, int, int, int]:
    """Verify constructive scalar(q, u, survivors) match across all 40 Cell*Defs files + dead radBank_eq."""
    rows = L.survivors()
    matched_files = 0
    total_defs_bytes = 0
    kept_non_rad_bytes = 0
    for q, u in cells():
        f = SRC / f"Uniform2752FinalPProductCell{q}_{u}Defs.lean"
        if not f.exists():
            continue
        values, radii = S.scalar(q, u, rows)
        miss = S.check_lean(ROOT, q, u, values, radii)
        assert miss == 0, f"mismatch on ({q}, {u}): {miss}"
        matched_files += 1
        raw_b = f.read_bytes()
        total_defs_bytes += len(raw_b)
        txt = raw_b.decode("utf-8")
        # Everything outside rawRad..radBank and scalar0 stays (imports, quota, bank11..0, V, Oe, O, G, L)
        m_rad = re.search(
            r"def rawRad\w+.*?(?=def quota\w+)", txt, flags=re.S
        )
        m_sc = re.search(
            r"def scalar0_\w+.*?(?=set_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\ndef bank11_)",
            txt,
            flags=re.S,
        )
        cut = (len(m_rad.group(0).encode()) if m_rad else 0) + (
            len(m_sc.group(0).encode()) if m_sc else 0
        )
        # Replacement per cell: ~380 B of eval% calls into shared computeCellValT / computeCellRadBank
        kept_non_rad_bytes += len(raw_b) - cut + 380

    assert matched_files == 40
    # Add 2,400 B once in Uniform2752FinalPProductScalarV2.lean for computeCellValT & computeCellRadBank
    kept_non_rad_bytes += 2400

    # Verify zero callers of radBank*_eq outside its own StepG (37 files) and StepC (7_16, 8_16) definitions
    rad_eq_re = re.compile(r"\bradBank\d+_\d+_eq\b")
    build_rad_re = re.compile(r"\bbuildRadBank\d+_\d+\b")
    dead_step_bytes = 0
    dead_holders = 0
    for p in sorted(SRC.glob("*.lean")):
        txt = p.read_text()
        is_holder = p.name.startswith("Uniform2752FinalPProductCell") and (
            p.name.endswith("StepG.lean")
            or p.name
            in (
                "Uniform2752FinalPProductCell7_16StepC.lean",
                "Uniform2752FinalPProductCell8_16StepC.lean",
            )
        )
        is_defs = p.name.startswith("Uniform2752FinalPProductCell") and p.name.endswith(
            "Defs.lean"
        )
        if not is_holder:
            assert not rad_eq_re.search(txt), f"unexpected caller in {p.name}"
        if not (is_holder or is_defs):
            assert not build_rad_re.search(txt), f"unexpected buildRadBank caller in {p.name}"
        if is_holder:
            dead_holders += 1
            for ln in txt.splitlines(keepends=True):
                if any(
                    k in ln
                    for k in (
                        "radSub_eq_",
                        "natBank_unfold4",
                        "radBank",
                        "buildRadBank",
                    )
                ):
                    dead_step_bytes += len(ln.encode())
    assert dead_holders == 39
    return matched_files, total_defs_bytes, kept_non_rad_bytes, dead_step_bytes


def verify_b6_2_alias29_cached() -> tuple[int, int, int]:
    """Verify sole importer, strictly sorted Query.index, and 978/978 duplicate hex match."""
    acr_path = SRC / "Alias29CachedRows.lean"
    acr_bytes = acr_path.stat().st_size
    acr_txt = acr_path.read_text()

    eval_files = sorted(
        list(SRC.glob("Alias29Eval*.lean")) + list(SRC.glob("Alias29MEval*.lean"))
    )
    assert len(eval_files) == 142
    eval_bytes = sum(f.stat().st_size for f in eval_files)

    # Verify Alias29CachedRows.lean is the sole importer across all src/*.lean
    imp_re = re.compile(r"^import Alias29M?Eval\d+", re.M)
    for p in SRC.glob("*.lean"):
        if p.name != "Alias29CachedRows.lean":
            assert not imp_re.search(p.read_text()), f"unexpected importer {p.name}"

    entries = re.findall(
        r"\.entry ⟨(true|false),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩ \((-?0x[0-9a-fA-F]+)(?::Int)?\)",
        acr_txt,
    )
    assert len(entries) == 978

    def q_index(mk: int, b: int, s: int, m: int, k: int, a: int, c: int) -> int:
        return (((((mk * 11 + b) * 5 + s) * 5 + m) * 7 + k) * 7 + a) * 7 + c

    idxs = [
        q_index(1 if e[0] == "true" else 0, *map(int, e[1:7])) for e in entries
    ]
    assert all(idxs[i] < idxs[i + 1] for i in range(len(idxs) - 1))

    eval_map: dict[tuple[str, int, int, int, int, int, int], int] = {}
    for ef in eval_files:
        t = ef.read_text()
        for b, s, m, k, a, c, v in re.findall(
            r"code (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) = \((-?0x[0-9a-fA-F]+):Int\)",
            t,
        ):
            eval_map[("false", int(b), int(s), int(m), int(k), int(a), int(c))] = int(
                v, 16
            )
        for b, s, m, k, a, c, v in re.findall(
            r"markValue (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) base = \((-?0x[0-9a-fA-F]+):Int\)",
            t,
        ):
            eval_map[("true", int(b), int(s), int(m), int(k), int(a), int(c))] = int(
                v, 16
            )

    assert len(eval_map) == 978
    for e in entries:
        key = (e[0], *map(int, e[1:7]))
        assert eval_map[key] == int(e[7], 16)

    # Measure fallback RLE+Base-85 single-copy size too (for non-eval% comparison)
    rle_stream = bytearray()
    for e in entries:
        v = int(e[7], 16)
        assert v >= 0
        rle_stream.extend(encode_sparse_nat(v))
    b85 = b85_decode(b85_encode(bytes(rle_stream)))
    assert b85 == bytes(rle_stream)

    return acr_bytes + eval_bytes, len(entries), len(eval_files) + 1


def verify_b6_3_full_low_keytrees() -> tuple[int, int, int]:
    """Verify bit-for-bit exact AST reconstruction of all 6 KeyTrees (20,474 nodes) in FullLowDefs."""
    path = SRC / "Uniform2752FinalPProductFullLowDefs.lean"
    raw_bytes = path.stat().st_size
    fld = path.read_text()

    kt_blocks = re.findall(
        r"def kt(\d) : KeyTree :=\n(.*?)(?=\n(?:set_option|/--|def ))",
        fld,
        flags=re.S,
    )
    assert len(kt_blocks) == 6
    tok_re = re.compile(r"\.node|\.leaf|0x[0-9a-fA-F]+|\(|\)")

    def parse_tree(text: str):
        toks = tok_re.findall(text)
        pos = 0

        def parse():
            nonlocal pos
            assert toks[pos] == "("
            pos += 1
            kind = toks[pos]
            pos += 1
            if kind == ".leaf":
                a, b, c, d = (int(toks[pos + i], 16) for i in range(4))
                pos += 4
                assert toks[pos] == ")"
                pos += 1
                key = (
                    a
                    if a >= (1 << 72)
                    else (a | (b << 18) | (c << 36) | (d << 54))
                )
                return ("leaf", key, (a, b, c, d))
            assert kind == ".node"
            split = int(toks[pos], 16)
            pos += 1
            l = parse()
            r = parse()
            assert toks[pos] == ")"
            pos += 1
            return ("node", split, l, r)

        t = parse()
        assert pos == len(toks)
        return t

    def build_from_real_keys(real_keys: list[int], total_leaves: int):
        leaves = []
        for k in real_keys:
            q = (
                k & 0x3FFFF,
                (k >> 18) & 0x3FFFF,
                (k >> 36) & 0x3FFFF,
                (k >> 54) & 0x3FFFF,
            )
            leaves.append(("leaf", k, q))
        for idx in range(total_leaves - len(real_keys)):
            pk = (1 << 72) + idx
            leaves.append(("leaf", pk, (pk, 0, 0, 0)))

        def build(sl):
            if len(sl) == 1:
                return sl[0]
            mid = len(sl) // 2
            l = build(sl[:mid])
            r = build(sl[mid:])
            cur = r
            while cur[0] == "node":
                cur = cur[2]
            return ("node", cur[1], l, r)

        return build(leaves)

    total_leaves_all = 0
    total_real_keys = 0
    for _, body in kt_blocks:
        t = parse_tree(body)
        real_keys: list[int] = []

        def collect(node):
            if node[0] == "leaf":
                if node[1] < (1 << 72):
                    real_keys.append(node[1])
            else:
                collect(node[2])
                collect(node[3])

        def count_leaves(node) -> int:
            return (
                1
                if node[0] == "leaf"
                else count_leaves(node[2]) + count_leaves(node[3])
            )

        collect(t)
        tl = count_leaves(t)
        assert build_from_real_keys(real_keys, tl) == t
        total_leaves_all += tl
        total_real_keys += len(real_keys)

    assert total_leaves_all == 10240 and total_real_keys == 6831
    return raw_bytes, total_leaves_all, total_real_keys


def verify_b6_4_ebank_defs() -> tuple[int, int, int]:
    """Verify lossless zero-byte RLE + Base-85 round-trip packing of Uniform2752FinalPProductEBankDefs.lean."""
    path = SRC / "Uniform2752FinalPProductEBankDefs.lean"
    orig_txt = path.read_text()
    raw_bytes = len(orig_txt.encode("utf-8"))

    hexes = re.findall(r"0x[0-9a-fA-F]+", orig_txt)
    assert len(hexes) == 5138
    vals = [int(h, 16) for h in hexes]
    uniq_vals: list[int] = []
    val_to_idx: dict[int, int] = {}
    for v in vals:
        if v not in val_to_idx:
            val_to_idx[v] = len(uniq_vals)
            uniq_vals.append(v)
    assert len(uniq_vals) == 4972

    stream = bytearray()
    for v in uniq_vals:
        stream.extend(encode_sparse_nat(v))
    b85 = b85_encode(bytes(stream))

    dec_buf = b85_decode(b85)
    pos = 0
    dec_pool: list[int] = []
    while pos < len(dec_buf):
        v, pos = decode_sparse_nat(dec_buf, pos)
        dec_pool.append(v)
    assert dec_pool == uniq_vals

    def repl(m: re.Match[str]) -> str:
        return f"(ep {val_to_idx[int(m.group(0), 16)]})"

    header_inject = (
        "namespace Uniform2754.ChainDetailed.Product.SharedEBank\n"
        f'private def ebankBlob : String := "{b85}"\n'
        "set_option maxHeartbeats 0 in\n"
        "private def ebankPool : CellCommon.NatBank := eval% decodeNatBank ebankBlob\n"
        "@[inline] private def ep (i : Nat) : Nat := ebankPool.get i\n"
    )
    rewritten = orig_txt.replace(
        "import Uniform2752FinalPProductCellCommon\n",
        "import Mathlib.Tactic.Eval\nimport Uniform2752FinalPProductCellCommon\n",
        1,
    ).replace(
        "namespace Uniform2754.ChainDetailed.Product.SharedEBank\n",
        header_inject,
        1,
    )
    rewritten = re.sub(r"0x[0-9a-fA-F]+", repl, rewritten)
    rec_idxs = [int(x) for x in re.findall(r"\(ep (\d+)\)", rewritten)]
    assert [dec_pool[i] for i in rec_idxs] == vals

    packed_bytes = len(rewritten.encode("utf-8")) + 1400  # decoder helper in CellCommon
    return raw_bytes, packed_bytes, raw_bytes - packed_bytes


def main() -> None:
    n_cells, c_raw, c_est_after, dead_step = verify_b6_1_cell_defs()
    a_raw, a_entries, a_files = verify_b6_2_alias29_cached()
    fl_raw, fl_leaves, fl_keys = verify_b6_3_full_low_keytrees()
    eb_raw, eb_pack, eb_save = verify_b6_4_ebank_defs()
    print(
        f"b6_1_2 cells={n_cells} cell_defs_raw={c_raw} cell_defs_after_est={c_est_after} "
        f"dead_step_bytes={dead_step} alias29_raw={a_raw} alias29_files={a_files} alias29_entries={a_entries}"
    )
    print(
        f"b6_3_4 fulllow_raw={fl_raw} leaves={fl_leaves} real_keys={fl_keys} "
        f"ebank={eb_raw}->{eb_pack}(-{eb_save})"
    )


if __name__ == "__main__":
    main()
