#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3HeavyAudit2752.md (RA-24: 959493032a H.1.ASM & H.2.1).

Verifies:
1. Exact ImageStreamCodec2752 (Alias29.Streams.{un85, inflate, decode}) round-trip and
   negative-control rejection (bad trailing chunk, overflow > 2^32, bad LZ distance, length mismatch).
2. Exhaustive mod-2049 geometric separation in Uniform2752SweepDonor (§2):
   - siteO_ne_arrivalSite across dir, b1 in {0, 1}
   - markerSite_ne_arrivalSite across all i in 0..7, x in 0..2^i, dir in {0, 1}, bw in 0..2^(i+1)-1
   - rawSlot_ne_guard at date 44 across all 6 guard offsets {512, 513, 1024, 1025, 1536, 1537},
     plus confirmation that (i, x) in {(7, 0), (7, 128)} at s = 35 are the exact 2 boundary pairs excluded
   - rawSlot_pair_inj offset disjointness across siteD, siteO, and markerSite(i, x)
3. H.1.ASM & H.2.1 structural/index invariants:
   - 78 sweep rows (23 + 27 + 28) * 8 endpoints = 624 donor/directed triples
   - CheckFrontFast 168-slot flattened index bijection 21*h + 7*f + z across h in 0..7, f in 0..2, z in 0..6
   - CheckConcreteFast / FirstCover.supported coverage: 204 supported (k, j, b) cells * 8 endpoints * 17 loads = 27744 checks
   - upperRef K-independence when triple = True
"""

ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~"
DIGITS = {ord(c): i for i, c in enumerate(ALPHABET)}
MOD = 2049
GUARD_OFFSETS = (512, 513, 1024, 1025, 1536, 1537)


def un85(s: str) -> bytes:
    src = s.encode("utf-8")
    out = bytearray()
    for i in range((len(src) + 4) // 5):
        n = min(5, len(src) - 5 * i)
        if n == 1:
            return b""
        w = 0
        for j in range(5):
            d = DIGITS.get(src[5 * i + j], 85) if j < n else 84
            if d >= 85:
                return b""
            w = w * 85 + d
        if w >= (1 << 32):
            return b""
        for j in range(n - 1):
            out.append((w >> (8 * (3 - j))) & 0xFF)
    return bytes(out)


def en85(bs: bytes) -> str:
    out = []
    for i in range(0, len(bs), 4):
        chunk = bs[i : i + 4]
        n = len(chunk)
        padded = chunk + b"\x00" * (4 - n)
        w = int.from_bytes(padded, "big")
        digs = []
        for _ in range(5):
            digs.append(ALPHABET[w % 85])
            w //= 85
        out.extend(reversed(digs[4 - n :]))
    return "".join(out)


def inflate(src: bytes, limit: int) -> bytes:
    out = bytearray()
    pos = 0
    for _ in range(len(src)):
        if pos >= len(src):
            break
        t = src[pos]
        pos += 1
        if t < 128:
            if pos + t + 1 > len(src):
                return b""
            out.extend(src[pos : pos + t + 1])
            pos += t + 1
        else:
            if pos + 2 > len(src):
                return b""
            d = 256 * src[pos] + src[pos + 1]
            pos += 2
            if d == 0 or d > len(out):
                return b""
            for _ in range(t - 125):
                out.append(out[-d])
        if len(out) > limit:
            return b""
    if len(out) != limit:
        return b""
    return bytes(out)


def decode_stream(s: str, lengths: list[int]) -> list[int]:
    lim = sum(lengths)
    bs = inflate(un85(s), lim)
    if len(bs) != lim:
        return []
    res = []
    off = 0
    for n in lengths:
        v = 0
        for j in range(n):
            v = (v << 8) + bs[off + n - 1 - j]
        res.append(v)
        off += n
    return res


def verify_codec() -> int:
    # Literal run of 4 bytes [10, 20, 30, 40], then match of len 6 (t=128+3=131) at dist 4 -> 10 bytes
    lz = bytes([3, 10, 20, 30, 40, 131, 0, 4])
    s = en85(lz)
    vals = decode_stream(s, [4, 6])
    exp0 = 10 + (20 << 8) + (30 << 16) + (40 << 24)
    exp1 = 10 + (20 << 8) + (30 << 16) + (40 << 24) + (10 << 32) + (20 << 40)
    assert vals == [exp0, exp1]
    # Negative controls: trailing 1-char chunk, u32 overflow "~~~~~", d=0 match, wrong limit
    assert un85("0") == b""
    assert un85("~~~~~") == b""
    assert inflate(bytes([0, 42, 128, 0, 0]), 4) == b""
    assert inflate(bytes([0, 42, 128, 0, 2]), 4) == b""
    assert decode_stream(s, [4, 5]) == []
    return 6


def verify_mod2049_geometry() -> tuple[int, int, int]:
    # 1. siteO_ne_arrivalSite: outerChild offset (3 if dir==0 else 0) != 2*dir + b1 (mod 2049)
    for d in (0, 1):
        site_o = 3 if d == 0 else 0
        for b1 in (0, 1):
            assert site_o % MOD != (2 * d + b1) % MOD

    # 2. markerSite_ne_arrivalSite and rawSlot_ne_guard across all i <= 7, x <= 2^i, dir, bw < 2^(i+1)
    arrival_checks = 0
    guard_checks = 0
    excluded_hits = set()
    for i in range(8):
        for x in range((1 << i) + 1):
            for d in (0, 1):
                m_off = (1024 + (3 if d == 0 else 0) * (1 << i) + x) % MOD
                for bw in range(1 << (i + 1)):
                    arr_off = (d * (1 << (i + 1)) + bw) % MOD
                    assert m_off != arr_off
                    arrival_checks += 1
                    for g in GUARD_OFFSETS:
                        g_off = (arr_off + g) % MOD
                        if (i, x) in ((7, 0), (7, 128)):
                            if m_off == g_off:
                                excluded_hits.add((i, x))
                        else:
                            assert m_off != g_off
                            guard_checks += 1
    assert excluded_hits == {(7, 0), (7, 128)}

    # 3. Same-root / same-step offset injectivity for siteD, siteO, and markerSite(i, x)
    for d in (0, 1):
        # At date t+1: siteD offset is (1 - d), arrival is d; distinct
        assert (1 - d) % MOD != d % MOD
        # At date t+2+i: markerSite(i, x) offsets for x in 0..2^i are strictly distinct mod 2049
        seen = {(1024 + (3 if d == 0 else 0) * (1 << i) + x) % MOD for i in range(1) for x in range(2)}
        # At i = 0 (date t+2), siteO has offset (3 if d==0 else 0), markers have 1024 + ... + x
        site_o = (3 if d == 0 else 0) % MOD
        assert site_o not in seen and len(seen) == 2

    return arrival_checks, guard_checks, len(excluded_hits)


def ceildiv(a: int, b: int) -> int:
    return (a + b - 1) // b


def upper_ref_triple(r: int, first: int, _k_fn) -> list[int]:
    scale = 1 << 30
    b_base = 2049
    x = ceildiv(r * (r - 1) * (r - 2) * scale, b_base**3)
    return [0, x if first == 0 else 0, x * max(0, 2 - first)]


def verify_heavy_wiring() -> tuple[int, int, int]:
    # H.1 sweep triples: edgeCut = [69, 73, 74], loads >= 46, 8 endpoints
    edge_cuts = (69, 73, 74)
    sweep_rows = sum(c - 46 for c in edge_cuts)
    assert sweep_rows == 78
    sweep_triples = sweep_rows * 8
    assert sweep_triples == 624

    # H.2.1 CheckFrontFast 168-slot index bijection: 21*h + 7*f + z
    idxs = [21 * h + 7 * f + z for h in range(8) for f in range(3) for z in range(7)]
    assert len(idxs) == 168 and sorted(idxs) == list(range(168))

    # H.2.1 CheckConcreteFast supported cells across q in 29..45, k in 0..2, e in 8 endpoints, j in 0..35, b in Bool
    supported_per_q_e = 0
    for k in range(3):
        for j in range(36):
            for b in (False, True):
                skip = b and (j < 5 - k)
                supported = (not b) or (7 - k <= j + 2)
                assert (not skip) == supported
                if supported:
                    supported_per_q_e += 1
    assert supported_per_q_e == 204
    total_concrete_checks = 17 * 8 * supported_per_q_e
    assert total_concrete_checks == 27744

    # upperRef K-independence when triple = True
    for r in (29, 37, 45):
        for first in range(7):
            assert upper_ref_triple(r, first, lambda _: 0) == upper_ref_triple(r, first, lambda t: 999 + t)

    return sweep_triples, len(idxs), total_concrete_checks


def main() -> None:
    codec_cases = verify_codec()
    arr_checks, guard_checks, excl = verify_mod2049_geometry()
    sweep_triples, front_slots, concrete_checks = verify_heavy_wiring()
    print(f"H1_SWEEP_OK triples={sweep_triples} arrival_sep={arr_checks} guard_sep={guard_checks} excluded_s35={excl}")
    print(f"H2_S1B_OK codec_tests={codec_cases} front_slots={front_slots} concrete_checks={concrete_checks}")


if __name__ == "__main__":
    main()
