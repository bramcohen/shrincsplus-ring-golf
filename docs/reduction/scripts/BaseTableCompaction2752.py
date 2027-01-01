"""Verify constructive eval% and lossless Base-85 compaction of base-closure tables (B6)."""

from pathlib import Path
import re
import subprocess
import sys

SCRIPTS_DIR = Path(__file__).resolve().parent
ROOT = SCRIPTS_DIR.parents[2]
SRC = ROOT / "src"

sys.path.insert(0, str(SCRIPTS_DIR))
sys.path.insert(0, str(ROOT / "tools"))
from build import EXTERNAL_ROOTS, header_imports  # noqa: E402
import Uniform2754WorkerThreeProductLinear as L  # noqa: E402
from Uniform2754WorkerThreeProductPairs import cells  # noqa: E402
import Uniform2754WorkerThreeProductScalar as S  # noqa: E402

INT3_REV = "a57edc065863c92784bacaa77ebf463b27a0b992"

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


def verify_b6_5_rim_arithmetic() -> str:
    """Verify B6-5 caller graph, import edits, exact dead bytes, and eval% acyclicity on a57edc0658."""
    names = (
        subprocess.check_output(
            ["git", "ls-tree", "-r", "--name-only", INT3_REV, "src"], cwd=ROOT
        )
        .decode()
        .splitlines()
    )
    paths = {
        s[4:-5].replace("/", "."): s for s in names if s.endswith(".lean")
    }
    batch_in = "".join(f"{INT3_REV}:{s}\n" for s in paths.values()).encode()
    data = subprocess.check_output(
        ["git", "cat-file", "--batch"], cwd=ROOT, input=batch_in
    )

    texts: dict[str, str] = {}
    sizes: dict[str, int] = {}
    imports: dict[str, set[str]] = {}
    pos = 0
    for mod in paths:
        end = data.index(b"\n", pos)
        n = int(data[pos:end].split()[2])
        raw = data[end + 1 : end + 1 + n]
        pos = end + 2 + n
        sizes[mod] = n
        txt = raw.decode()
        texts[mod] = txt
        imports[mod] = set(header_imports(txt))
    assert pos == len(data)

    def closure(roots: set[str]) -> set[str]:
        seen: set[str] = set()
        todo = set(roots)
        while todo:
            m = todo.pop()
            if m in seen or m.split(".")[0] in EXTERNAL_ROOTS:
                continue
            seen.add(m)
            todo.update(imports.get(m, ()))
        return seen

    live = closure({"Uniform2752FinalAssembly2752"})
    assert len(live) == 8966

    def callers(sym: str) -> list[str]:
        rx = re.compile(rf"\b{re.escape(sym)}\b")
        return sorted(m for m in live if rx.search(texts[m]))

    def importers(target: str) -> list[str]:
        return sorted(m for m in live if target in imports[m])

    # Gap (1): transfer_le_of_replay is called at Uniform2754Envelope.lean:35 (keep it);
    # MixedAccuracy / transfer_le_of_accuracy / candidate78_margin / MarginCheck / Margin are dead.
    assert callers("transfer_le_of_replay") == [
        "Uniform2754Envelope",
        "Uniform2754RimArithmetic",
    ]
    assert callers("MixedReplay") == [
        "Uniform2754Envelope",
        "Uniform2754RimArithmetic",
    ]
    assert callers("transfer_le_of_accuracy") == ["Uniform2754RimArithmetic"]
    assert callers("MixedAccuracy") == ["Uniform2754RimArithmetic"]
    assert callers("candidate78_margin") == [
        "Uniform2754RimArithmetic",
        "Uniform2754RimArithmeticMarginCheck",
    ]
    assert callers("marginChecked") == ["Uniform2754RimArithmeticMarginCheck"]
    assert importers("Uniform2754RimArithmeticMarginCheck") == [
        "Uniform2754RimArithmetic"
    ]
    assert importers("Uniform2754RimArithmeticMargin") == [
        "Uniform2754RimArithmeticMarginCheck"
    ]

    # Gap (2): *28 files and declarations appear only in EndInterval{Aggregate,Radius,Checked,Result,Only28}
    end28_mods = {
        "Uniform2754RimArithmeticEndIntervalAggregate",
        "Uniform2754RimArithmeticEndIntervalRadius",
        "Uniform2754RimArithmeticEndIntervalChecked",
        "Uniform2754RimArithmeticEndIntervalResult",
        "Uniform2754RimArithmeticEndIntervalOnly28",
    }
    for sym in (
        "aggregate28",
        "aggregateRadius28",
        "out28",
        "agreesAt28",
        "final28",
    ):
        assert set(callers(sym)) <= end28_mods, (sym, callers(sym))
    assert importers("Uniform2754RimArithmeticEndIntervalOnly28") == [
        "Uniform2754RimArithmeticEndIntervalAggregate"
    ]
    assert importers("Uniform2754RimArithmeticEndIntervalFresh28") == [
        "Uniform2754RimArithmeticEndIntervalOnly28"
    ]

    # B6-5c dead files & sole importers
    assert callers("grid_shelf") == [
        "Uniform2754RimArithmeticEndIntervalGrid34Closed2752"
    ]
    assert importers("Uniform2754RimArithmeticEndIntervalGrid34Closed2752") == [
        "Uniform2754RimArithmeticFusionDepotEarly34Closed2752"
    ]
    assert importers("Uniform2754RimArithmeticFusionLate34DataClosed2752") == [
        "Uniform2754RimArithmeticFusionDepotLate34Closed2752"
    ]
    assert importers("ShrinkDepot2752") == [
        "Uniform2754RimArithmeticFusionEarly34DataClosed2752",
        "Uniform2754RimArithmeticFusionLate34DataClosed2752",
    ]

    def line_bytes(mod: str, line_nums_1idx: list[int]) -> int:
        lns = texts[mod].splitlines(keepends=True)
        return sum(len(lns[i - 1].encode()) for i in line_nums_1idx)

    # B6-5a Stage 1: zeroing 2,749 unread candidate78 entries + deleting MarginCheck, Margin, RimArithmetic:1,65-79
    c78_lines = texts[
        "Uniform2754RimArithmeticEndExact78Closed2752"
    ].splitlines(keepends=True)
    c, h, live_e, dead_e = 0, 0, 0, 0
    zeroed = list(c78_lines[:7])
    for ln in c78_lines[7:3167]:
        if ln.startswith("  [") and not (c == 0 and h == 0):
            c += 1
            h = 0
        if (h <= 2) or (c < 6 and c + h <= 34):
            live_e += 1
            zeroed.append(ln)
        else:
            dead_e += 1
            m = re.match(r"^(\s*\[?)(.*?)(\]*,?\n)$", ln)
            assert m
            zeroed.append(f"{m.group(1)}0{m.group(3)}")
        h += 1
    assert (c, h, live_e, dead_e) == (78, 1, 411, 2749)
    zeroed.extend(c78_lines[3167:])
    c78_orig = sizes["Uniform2754RimArithmeticEndExact78Closed2752"]
    c78_zeroed = sum(len(x.encode()) for x in zeroed)
    ra_dead = line_bytes("Uniform2754RimArithmetic", [1, *range(65, 80)])
    b65a_s1 = (
        (c78_orig - c78_zeroed)
        + sizes["Uniform2754RimArithmeticMarginCheck"]
        + sizes["Uniform2754RimArithmeticMargin"]
        + ra_dead
    )

    # B6-5b: Fresh28 + Only28 + *28 decls in EndInterval{Aggregate,Radius,Checked,Result}
    agg_dead = line_bytes(
        "Uniform2754RimArithmeticEndIntervalAggregate", [1, *range(72, 78), 79]
    )
    rad_dead = line_bytes(
        "Uniform2754RimArithmeticEndIntervalRadius", [*range(73, 79), 80]
    )
    chk_dead = line_bytes(
        "Uniform2754RimArithmeticEndIntervalChecked", [*range(20, 25), 31]
    )
    res_dead = line_bytes(
        "Uniform2754RimArithmeticEndIntervalResult",
        [*range(33, 43), 56, *range(65, 73), 75, 79, 81],
    )
    b65b = (
        sizes["Uniform2754RimArithmeticEndIntervalFresh28"]
        + sizes["Uniform2754RimArithmeticEndIntervalOnly28"]
        + agg_dead
        + rad_dead
        + chk_dead
        + res_dead
    )

    # B6-5c: Late34Data + Grid34 + ShrinkDepot2752 + DepotEarly34:1 + DepotLate34 (786->768 B) + Early34Data:1,3,10,293..663
    dep_e_dead = line_bytes(
        "Uniform2754RimArithmeticFusionDepotEarly34Closed2752", [1]
    )
    dep_l_net = sizes[
        "Uniform2754RimArithmeticFusionDepotLate34Closed2752"
    ] - 768
    early_dead = line_bytes(
        "Uniform2754RimArithmeticFusionEarly34DataClosed2752",
        [1, 3, 10, *range(293, 664)],
    )
    b65c = (
        sizes["Uniform2754RimArithmeticFusionLate34DataClosed2752"]
        + dep_l_net
        + sizes["Uniform2754RimArithmeticEndIntervalGrid34Closed2752"]
        + dep_e_dead
        + early_dead
        + sizes["ShrinkDepot2752"]
    )
    early_grid_rem = (
        sizes["Uniform2754RimArithmeticFusionEarly34DataClosed2752"]
        - early_dead
    )

    # B6-5d: Verify 350-row triangular b*(b+1)/2 + a block layout in Early34.grid
    early_lines = texts[
        "Uniform2754RimArithmeticFusionEarly34DataClosed2752"
    ].splitlines()
    grid_line = early_lines[290]
    assert grid_line.startswith("def grid : Cap.Grid := [") and grid_line.endswith("]")
    grid_items = [
        x.strip()
        for x in grid_line.removeprefix("def grid : Cap.Grid := [")
        .removesuffix("]")
        .split(",")
    ]
    expected_grid_items: list[str] = []
    for b_cut in range(4):
        for a_cut in range(b_cut + 1):
            if (a_cut, b_cut) in ((2, 2), (3, 3)):
                expected_grid_items.extend(["[]"] * 35)
            else:
                expected_grid_items.extend(
                    [f"g{a_cut}{b_cut}_{c_idx}" for c_idx in range(35)]
                )
    assert len(grid_items) == 350 and grid_items == expected_grid_items

    # B6-5e: Verify unique pattern grouping & exact 5,172 job pairs across 9 ScaleAdaptiveCompact files
    sac_mods = sorted(m for m in live if "ScaleAdaptiveCompact" in m)
    assert len(sac_mods) == 9
    sac_bytes = sum(sizes[m] for m in sac_mods)
    sac_claims = 0
    sac_pairs = 0
    sac_after_est = 650  # shared buildClaims + RTree helper
    for m in sac_mods:
        t = texts[m]
        m_all = re.search(
            r"private def allClaims : List Certified := \[([^\]]+)\]", t
        )
        assert m_all
        ids = [
            int(s.strip().removeprefix("entry"))
            for s in m_all.group(1).split(",")
        ]
        assert len(set(ids)) == len(ids)
        lefts = dict(
            re.findall(r"private def left(\d+) : List Pair := \[([^\]]+)\]", t)
        )
        assert len(lefts) == len(ids)
        pairs_here = sum(v.count("(d") for v in lefts.values())
        assert all(v.count("(d") >= 1 for v in lefts.values())
        sac_claims += len(ids)
        sac_pairs += pairs_here
        alias_b = sum(
            len(f"def right{pid}:=rTree.get 9 {idx}\n".encode())
            for idx, pid in enumerate(ids)
        )
        sac_after_est += 800 + alias_b
    assert (sac_claims, sac_pairs) == (2714, 5172)

    # Acyclicity & TrimBlock-independence checks for B6-5a Stage 2 & B6-5d eval% producers
    b65a_prod = {
        "Uniform2754RimArithmeticColumn",
        "Uniform2754RimArithmeticScaleCenter",
        "Uniform2754RimArithmeticOne",
        "Uniform2754RimArithmeticDouble",
        "Uniform2754RimArithmeticSide",
        "Uniform2754RimArithmeticScaleAdaptiveEarly",
    }
    b65a_cl = closure(b65a_prod)
    assert "Uniform2754RimArithmeticEndExact78Closed2752" not in b65a_cl
    assert not any("TrimBlock" in m or "TrimTree" in m for m in b65a_cl)

    b65d_cl = closure({"Uniform2754RimArithmeticScaleAdaptiveAll"})
    assert "Uniform2754RimArithmeticFusionEarly34DataClosed2752" not in b65d_cl
    assert not any("TrimBlock" in m or "TrimTree" in m for m in b65d_cl)

    touched25 = {
        "Uniform2754RimArithmeticEndExact78Closed2752",
        "Uniform2754RimArithmeticMarginCheck",
        "Uniform2754RimArithmeticMargin",
        "Uniform2754RimArithmetic",
        "Uniform2754RimArithmeticEndIntervalFresh28",
        "Uniform2754RimArithmeticEndIntervalOnly28",
        "Uniform2754RimArithmeticEndIntervalAggregate",
        "Uniform2754RimArithmeticEndIntervalRadius",
        "Uniform2754RimArithmeticEndIntervalChecked",
        "Uniform2754RimArithmeticEndIntervalResult",
        "Uniform2754RimArithmeticFusionLate34DataClosed2752",
        "Uniform2754RimArithmeticFusionDepotLate34Closed2752",
        "Uniform2754RimArithmeticEndIntervalGrid34Closed2752",
        "Uniform2754RimArithmeticFusionDepotEarly34Closed2752",
        "Uniform2754RimArithmeticFusionEarly34DataClosed2752",
        "ShrinkDepot2752",
        *sac_mods,
    }
    assert len(touched25) == 25
    base_bytes = sum(sizes[m] for m in touched25)
    dead_total = b65a_s1 + b65b + b65c
    return (
        f"b6_5 live_mods={len(live)} touched25_raw={base_bytes} "
        f"b65a_s1={b65a_s1}(c78={c78_orig}->{c78_zeroed},{live_e}/{live_e+dead_e}) "
        f"b65b={b65b} b65c={b65c} dead_total={dead_total}(-7f) "
        f"early_grid={early_grid_rem}(350r) sac9={sac_bytes}->{sac_after_est}(2714c,5172p)"
    )


def main() -> None:
    n_cells, c_raw, c_est_after, dead_step = verify_b6_1_cell_defs()
    a_raw, a_entries, a_files = verify_b6_2_alias29_cached()
    fl_raw, fl_leaves, fl_keys = verify_b6_3_full_low_keytrees()
    eb_raw, eb_pack, eb_save = verify_b6_4_ebank_defs()
    b65_summary = verify_b6_5_rim_arithmetic()
    print(
        f"b6_1_4 cells={n_cells} cell_defs_raw={c_raw}->{c_est_after} dead_step={dead_step} "
        f"alias29={a_raw}({a_files}f,{a_entries}e) fulllow={fl_raw}({fl_leaves}L,{fl_keys}k) "
        f"ebank={eb_raw}->{eb_pack}(-{eb_save})"
    )
    print(b65_summary)


if __name__ == "__main__":
    main()
