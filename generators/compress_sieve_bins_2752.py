"""Compress Uniform2752InteriorBandSieveBinsData0..33.lean via ImageStreamCodec2752 + eval%.

Splits structural metadata (M, eta, g, col, vlen) and value bytes into separate
LZ77+Base85 streams, verifying 100% bit-exact round-trip reconstruction for every entry.
"""

import ast
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "generators"))
import image_streams_2752 as IS  # noqa: E402


def unpack_py(mb: bytes, vb: bytes):
    n_rows = mb[0]
    mp = 1
    vp = 0
    rows = []
    for _ in range(n_rows):
        M, eta, n_gs = mb[mp], mb[mp + 1], mb[mp + 2]
        mp += 3
        gs = []
        for _ in range(n_gs):
            g, n_pairs = mb[mp], mb[mp + 1]
            mp += 2
            pairs = []
            for _ in range(n_pairs):
                col, vl = mb[mp], mb[mp + 1]
                mp += 2
                v = 0
                for j in range(vl):
                    v += vb[vp + j] << (8 * j)
                vp += vl
                pairs.append((col, v))
            gs.append((g, pairs))
        rows.append((M, eta, gs))
    assert mp == len(mb) and vp == len(vb)
    return rows


def encode_chunks(data: bytes) -> list[tuple[int, str]]:
    if not data:
        return []
    res = []
    for s in range(0, len(data), 60000):
        sub = data[s : s + 60000]
        enc = IS.encode(sub)
        assert IS.decode(enc) == sub
        assert '"' not in enc and "\\" not in enc
        res.append((len(sub), enc))
    return res


def do_one(idx: int) -> tuple[int, int, int]:
    p = ROOT / "src" / f"Uniform2752InteriorBandSieveBinsData{idx}.lean"
    txt = p.read_text(encoding="utf-8")
    old_b = len(txt.encode("utf-8"))
    _head, tail = txt.split("noncomputable def rows : Rows := ", 1)
    body, rest = tail.split("\ntheorem good00", 1)
    rows = ast.literal_eval(body.strip())
    mb = bytearray([len(rows)])
    vb = bytearray()
    assert len(rows) < 256
    for M, eta, gs in rows:
        assert M < 256 and eta < 256 and len(gs) < 256
        mb.extend([M, eta, len(gs)])
        for g, pairs in gs:
            assert g < 256 and len(pairs) < 256
            mb.extend([g, len(pairs)])
            for col, cnt in pairs:
                eb = cnt.to_bytes(max(1, (cnt.bit_length() + 7) // 8), "little")
                assert col < 256 and len(eb) < 256
                mb.extend([col, len(eb)])
                vb.extend(eb)
    assert unpack_py(bytes(mb), bytes(vb)) == rows
    m_chunks = encode_chunks(bytes(mb))
    v_chunks = encode_chunks(bytes(vb))
    lines = [
        "import Uniform2752InteriorBandSieveBinsTab",
        "",
        f"/-! `bins({idx})` packed via ImageStreamCodec2752 + `eval%`, with the check that it",
        f"holds the reference `bins {idx}`. -/",
        "",
        f"namespace Uniform2752InteriorBandSieveBinsData{idx}",
        "open Uniform2752InteriorBandSieveBinsTab",
        "",
        "set_option Elab.async false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
    ]
    for i, (_, s) in enumerate(m_chunks):
        lines.append(f'private def mStream{i} : String := "{s}"')
    for i, (_, s) in enumerate(v_chunks):
        lines.append(f'private def vStream{i} : String := "{s}"')
    m_expr = (
        " ++ ".join(
            f"Alias29.Streams.decode mStream{i} (List.replicate {n} 1)"
            for i, (n, _) in enumerate(m_chunks)
        )
        or "[]"
    )
    v_expr = (
        " ++ ".join(
            f"Alias29.Streams.decode vStream{i} (List.replicate {n} 1)"
            for i, (n, _) in enumerate(v_chunks)
        )
        or "[]"
    )
    lines.extend([
        "",
        "open scoped FastLit in",
        "noncomputable def rows : Rows := eval%",
        f"  unpackBinsRows ({m_expr}).toArray ({v_expr}).toArray",
        "",
        "theorem good00" + rest,
    ])
    out = "\n".join(lines)
    p.write_text(out, encoding="utf-8")
    return idx, old_b, len(out.encode("utf-8"))


def main() -> None:
    old_tot = new_tot = 0
    with ProcessPoolExecutor(max_workers=8) as ex:
        for idx, ob, nb in ex.map(do_one, range(34)):
            old_tot += ob
            new_tot += nb
            if idx in (0, 4, 10, 20, 33):
                print(f"BinsData{idx:2d}: {ob:,} B -> {nb:,} B", flush=True)
    bt_old = len(
        subprocess.check_output(
            ["git", "show", "HEAD:src/Uniform2752InteriorBandSieveBinsTab.lean"],
            cwd=ROOT,
        )
    )
    bt_new = (ROOT / "src" / "Uniform2752InteriorBandSieveBinsTab.lean").stat().st_size
    print(f"BinsData0..33 (34 files): {old_tot:,} B -> {new_tot:,} B (saved {old_tot - new_tot:,} B)")
    print(f"BinsTab:                  {bt_old:,} B -> {bt_new:,} B (delta {bt_new - bt_old:+,} B)")
    print(f"NET SAVED:                {(old_tot - new_tot) - (bt_new - bt_old):,} B")


if __name__ == "__main__":
    main()
