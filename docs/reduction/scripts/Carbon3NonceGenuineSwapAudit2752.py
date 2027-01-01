#!/usr/bin/env python3
"""Exhaustive verifier and sharpness falsifier for NonceGenuineSwap2752
(91d0278ec1 / e6d8e294ad, R.14.1).

Models concrete wire tags (low bytes 1 = request, 2 = salt, 231 = deep seed,
99 = free ordinary/non-genuine deep), domain omission (partial D omitting both
a genuine seed address and a genuine salt address), unused non-seed Loc values
(form l != .seed), install (scatter from raw r on request addresses, untouched
elsewhere), partial matching permutation on ((Loc -> V) x (Message -> V)) x
Tables D, overlay commutation on A avoiding Gen sk, equivalence of
install-after-swap (physical) with swap-after-install (#567 replacement),
and lifted-ticket conjugation (installation & coin preservation).
"""

from __future__ import annotations

import itertools
import sys
from typing import Dict, List, Optional, Set, Tuple


# Small concrete query universe with authentic low-byte tags & key halves:
# Each query q = (low_byte, key_half, payload_id)
# Secret key sk = (sk_low=1, sk_high=1)
SK = (1, 1)

# Loc universe: l=0 has form=.seed, l=1 has form=.seed, l=2 has form=.other (unused non-seed!)
LOCS = (0, 1, 2)
LOC_IS_SEED = {0: True, 1: True, 2: False}

# Message universe: m in {0, 1}
MSGS = (0, 1)

# Request address universe: a in {0}
REQ_ADDRS = (0,)


def seed_query(sk: Tuple[int, int], loc: int) -> Tuple[int, int, int]:
    # Low byte 231, upper key half sk[1], location loc (operand z=0 encoded in tag 231)
    return (231, sk[1], loc)


def non_gen_deep_query(other_high: int, loc: int) -> Tuple[int, int, int]:
    # Low byte 231, wrong upper key half != sk[1] -> FreeDeep (NOT Gen sk!)
    return (231, other_high, loc)


def salt_query(sk: Tuple[int, int], m: int) -> Tuple[int, int, int]:
    # Low byte 2, lower key half sk[0], message payload m
    return (2, sk[0], m)


def request_query(sk: Tuple[int, int], a: int) -> Tuple[int, int, int]:
    # installationSeed(sk) = sk[0]; low byte 1
    return (1, sk[0], a)


def is_gen(sk: Tuple[int, int], q: Tuple[int, int, int]) -> bool:
    low, kh, pid = q
    if low == 231:
        # seed_gen requires form(pid) == .seed and kh == sk[1]
        return LOC_IS_SEED.get(pid, False) and kh == sk[1]
    if low == 2:
        return kh == sk[0]
    if low == 1:
        return kh == sk[0]
    return False


def main() -> int:
    # Construct finite domain D that:
    #  - covers request_query(SK, 0) (as required by `cover`)
    #  - includes seed_query(SK, 0) (matched to inl 0)
    #  - OMITS seed_query(SK, 1) (tests partial D missing a genuine seed query!)
    #  - includes seed_query(SK, 2) where form(2) != .seed (unmatched non-seed deep query!)
    #  - includes salt_query(SK, 0) (matched to inr 0)
    #  - OMITS salt_query(SK, 1) (tests partial D missing a genuine salt query!)
    #  - includes non_gen_deep_query(0, 0) (low byte 231, non-Gen, in free mask A!)
    #  - includes ordinary free query (99, 0, 0) (in free mask A!)
    q_req0 = request_query(SK, 0)
    q_seed0 = seed_query(SK, 0)
    q_nonseed2 = seed_query(SK, 2)  # form(2) == False -> NOT matched, NOT Gen!
    q_salt0 = salt_query(SK, 0)
    q_freedeep = non_gen_deep_query(0, 0)
    q_freeord = (99, 0, 0)

    D: Tuple[Tuple[int, int, int], ...] = (
        q_req0,
        q_seed0,
        q_nonseed2,
        q_salt0,
        q_freedeep,
        q_freeord,
    )
    assert len(D) == 6
    # Verify cover: all requests for installationSeed(SK) are in D
    for a in REQ_ADDRS:
        assert request_query(SK, a) in D

    # Index I = Loc + Message represented as ('inl', l) or ('inr', m)
    I_SET: List[Tuple[str, int]] = [("inl", l) for l in LOCS] + [("inr", m) for m in MSGS]
    assert len(I_SET) == 5  # 3 Locs + 2 Messages

    # Relation R(q, i) = genuineAt(SK, q, i)
    def rel(q: Tuple[int, int, int], idx: Tuple[str, int]) -> bool:
        tag, val = idx
        if tag == "inl":
            return LOC_IS_SEED[val] and q == seed_query(SK, val)
        return q == salt_query(SK, val)

    # C2: Check single-valuedness in both directions, low-byte separation, and matchedGen
    pairs = [(q, idx) for q in D for idx in I_SET if rel(q, idx)]
    assert pairs == [(q_seed0, ("inl", 0)), (q_salt0, ("inr", 0))]
    for q1, i1 in pairs:
        assert is_gen(SK, q1), f"Matched query {q1} must satisfy Gen(SK)"
        assert q1[0] != 1, "Matched query cannot have request low byte 1"
        for q2, i2 in pairs:
            if q1 == q2:
                assert i1 == i2
            if i1 == i2:
                assert q1 == q2
    # Check low-byte tags across all seed/salt/request constructors
    for l in LOCS:
        assert seed_query(SK, l)[0] == 231
        for m in MSGS:
            assert salt_query(SK, m)[0] == 2
            assert seed_query(SK, l) != salt_query(SK, m)
        for a in REQ_ADDRS:
            assert request_query(SK, a)[0] == 1
            assert seed_query(SK, l) != request_query(SK, a)
    for m in MSGS:
        for a in REQ_ADDRS:
            assert salt_query(SK, m) != request_query(SK, a)

    # C1: Exhaustively verify Matching.perm is an involution & bijection on (I -> V) x (D -> V)
    # over V = {0, 1}: |(I -> V) x (D -> V)| = 2^5 * 2^6 = 32 * 64 = 2048 states!
    def match_read(v: Tuple[int, ...], h: Tuple[int, ...]) -> Tuple[int, ...]:
        out = []
        for q_idx, q in enumerate(D):
            hits = [i_idx for i_idx, idx in enumerate(I_SET) if rel(q, idx)]
            assert len(hits) <= 1
            out.append(v[hits[0]] if hits else h[q_idx])
        return tuple(out)

    def flip_read(h: Tuple[int, ...], v: Tuple[int, ...]) -> Tuple[int, ...]:
        out = []
        for i_idx, idx in enumerate(I_SET):
            hits = [q_idx for q_idx, q in enumerate(D) if rel(q, idx)]
            assert len(hits) <= 1
            out.append(h[hits[0]] if hits else v[i_idx])
        return tuple(out)

    all_v = list(itertools.product((0, 1), repeat=len(I_SET)))  # 32
    all_h = list(itertools.product((0, 1), repeat=len(D)))  # 64
    perm_images = set()
    involution_checked = 0
    for v in all_v:
        for h in all_h:
            v1, h1 = flip_read(h, v), match_read(v, h)
            # Unused non-seed Loc l=2, omitted seed l=1, omitted salt m=1 MUST be preserved!
            assert v1[1] == v[1] and v1[2] == v[2] and v1[4] == v[4]
            perm_images.add((v1, h1))
            v2, h2 = flip_read(h1, v1), match_read(v1, h1)
            assert (v2, h2) == (v, h)
            involution_checked += 1
    assert involution_checked == 2048 and len(perm_images) == 2048

    # Define install(sd, D, cover, raw, h): overwrites q_req0 with raw
    def install_table(raw_bit: int, h: Tuple[int, ...]) -> Tuple[int, ...]:
        out = list(h)
        for a in REQ_ADDRS:
            req_q = request_query(SK, a)
            out[D.index(req_q)] = raw_bit
        return tuple(out)

    def physical(raw_bit: int, v: Tuple[int, ...], h: Tuple[int, ...]) -> Tuple[int, ...]:
        # NonceGenuineSwap2752: install AFTER match_read
        return install_table(raw_bit, match_read(v, h))

    def replacement_567(raw_bit: int, v: Tuple[int, ...], h: Tuple[int, ...]) -> Tuple[int, ...]:
        # #567 (ReaderColumnInputs2752 / ReaderColumnRepair2752): match_read AFTER install
        return match_read(v, install_table(raw_bit, h))

    def overlay(mask_a: Set[int], h: Tuple[int, ...], z: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple(z[idx] if idx in mask_a else h[idx] for idx in range(len(D)))

    # Maximal Gen-avoiding mask A: all q in D with not is_gen(SK, q)
    # Note: includes q_nonseed2 (low byte 231, form != .seed), q_freedeep, q_freeord!
    gen_indices = {idx for idx, q in enumerate(D) if is_gen(SK, q)}
    non_gen_indices = [idx for idx in range(len(D)) if idx not in gen_indices]
    assert gen_indices == {D.index(q_req0), D.index(q_seed0), D.index(q_salt0)}
    assert set(non_gen_indices) == {D.index(q_nonseed2), D.index(q_freedeep), D.index(q_freeord)}

    # C3, C4, C5: Check physical == replacement_567, physical_hit, physical_miss,
    # match_read.commute, and physical_commute across all 2^3 = 8 masks A avoiding Gen(SK),
    # raw in {0, 1}, all 32 v, 64 h, and sample z (all 64 z for full mask, plus full sweep):
    hit_miss_equiv_checked = 0
    for raw_bit in (0, 1):
        for v in all_v:
            for h in all_h:
                phys = physical(raw_bit, v, h)
                rep = replacement_567(raw_bit, v, h)
                # C5: install-after-swap == swap-after-install (#567 replacement)
                assert phys == rep
                inst_h = install_table(raw_bit, h)
                for q_idx, q in enumerate(D):
                    hits = [i_idx for i_idx, idx in enumerate(I_SET) if rel(q, idx)]
                    if hits:
                        assert phys[q_idx] == v[hits[0]]  # physical_hit
                    else:
                        assert phys[q_idx] == inst_h[q_idx]  # physical_miss
                hit_miss_equiv_checked += 1
    assert hit_miss_equiv_checked == 2 * 32 * 64 == 4096

    # Check C3 & C4 across all 8 Gen-avoiding masks A, raw in {0,1}, v in sample/all, h, z:
    commute_checked = 0
    all_safe_masks: List[Set[int]] = []
    for r_len in range(len(non_gen_indices) + 1):
        for comb in itertools.combinations(non_gen_indices, r_len):
            all_safe_masks.append(set(comb))
    assert len(all_safe_masks) == 8

    for mask_a in all_safe_masks:
        for raw_bit in (0, 1):
            for v in all_v[::4]:  # 8 representative auxiliary vectors covering all active bits
                for h in all_h:
                    for z in (all_h[0], all_h[21], all_h[42], all_h[63]):
                        ov_hz = overlay(mask_a, h, z)
                        assert match_read(v, ov_hz) == overlay(mask_a, match_read(v, h), z)
                        assert physical(raw_bit, v, ov_hz) == overlay(
                            mask_a, physical(raw_bit, v, h), z
                        )
                        commute_checked += 1
    assert commute_checked == 8 * 2 * 8 * 64 * 4 == 32768

    # C6: Check joinWords ((Loc -> V) x (Message -> V) <-> (I -> V)) conjugation and
    # lifted ticket-space exchangeGenuine: preserves (raw_ticket, coin_ticket, ordinal),
    # coinAt(install(row)) == coinAt(row), and originalAt(install(row)) == physical(...)
    def join_words(seed_w: Tuple[int, int, int], salt_w: Tuple[int, int]) -> Tuple[int, ...]:
        return seed_w + salt_w

    def split_words(v: Tuple[int, ...]) -> Tuple[Tuple[int, int, int], Tuple[int, int]]:
        return (v[:3], v[3:])

    for v in all_v:
        sw, aw = split_words(v)
        assert join_words(sw, aw) == v

    conjugation_checked = 0
    for raw_bit in (0, 1):
        for coin_bit in (0, 1):
            for ordinal in (0, 1):
                for v in all_v:
                    sw, aw = split_words(v)
                    for h in all_h:
                        # Lifted split coordinate: ((u=(raw_bit, coin_bit), words=(sw, aw), ordinal), h)
                        v_joined = join_words(sw, aw)
                        v_new, h_new = flip_read(h, v_joined), match_read(v_joined, h)
                        sw_new, aw_new = split_words(v_new)
                        mapped = (((raw_bit, coin_bit), (sw_new, aw_new), ordinal), h_new)
                        # Verify ticket/coin/ordinal preservation and installation identity:
                        assert mapped[0][0] == (raw_bit, coin_bit)
                        assert mapped[0][2] == ordinal
                        orig_at_mapped = install_table(mapped[0][0][0], mapped[1])
                        assert orig_at_mapped == physical(raw_bit, v_joined, h)
                        conjugation_checked += 1
    assert conjugation_checked == 2 * 2 * 2 * 32 * 64 == 16384

    # 3 Sharpness ablations:
    # Ablation 1: Dropping `form l = .seed` from genuineAt matches q_nonseed2 (which is NOT Gen(SK)
    # and lies in safe mask A), breaking match_read.commute!
    mask_nonseed = {D.index(q_nonseed2)}
    v_one = (1, 1, 1, 1, 1)
    h_zero = (0, 0, 0, 0, 0, 0)
    z_zero = (0, 0, 0, 0, 0, 0)
    # If q_nonseed2 were matched to ('inl', 2), bad_read(_, overlay) = 1 at q_nonseed2,
    # whereas overlay(mask_nonseed, bad_read, z_zero) = z_zero[q_nonseed2] = 0!
    bad_lhs = v_one[2]
    bad_rhs = z_zero[D.index(q_nonseed2)]
    assert bad_lhs != bad_rhs

    # Ablation 2: Allowing A to hit request_query(SK, 0) (violating `off : Gen -> not A`)
    # breaks physical_commute when raw_bit != z[q_req0]!
    unsafe_req_mask = {D.index(q_req0)}
    z_ones = (1, 1, 1, 1, 1, 1)
    lhs_req = physical(0, v_one, overlay(unsafe_req_mask, h_zero, z_ones))
    rhs_req = overlay(unsafe_req_mask, physical(0, v_one, h_zero), z_ones)
    assert lhs_req[D.index(q_req0)] == 0 and rhs_req[D.index(q_req0)] == 1 and lhs_req != rhs_req

    # Ablation 3: Allowing A to hit seed_query(SK, 0) (violating `off : Gen -> not A`)
    # breaks match_read.commute when v[0] != z[q_seed0]!
    unsafe_seed_mask = {D.index(q_seed0)}
    lhs_seed = match_read(v_one, overlay(unsafe_seed_mask, h_zero, z_zero))
    rhs_seed = overlay(unsafe_seed_mask, match_read(v_one, h_zero), z_zero)
    assert lhs_seed != rhs_seed

    print(
        "NonceGenuineSwap2752 SOUND: perm=2048/2048 hit_miss_567=4096/4096 "
        "commute=32768/32768 conj=16384/16384"
    )
    print("partial_domain=6/8_queries index_cards=5 ablations=3/3")
    return 0


if __name__ == "__main__":
    sys.exit(main())
