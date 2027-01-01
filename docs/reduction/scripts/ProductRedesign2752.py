"""Fast exact replay of all 33-cell local invariants, bit bounds, op counts, and 99 tgt33 readouts for ProductRedesign2752."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from generators import CandidateOrdinaryTables as ord_tables
from generators import CandidateProduct as product
from generators import CandidateProductCells as cells


CHOSEN_33 = tuple(
    sorted([(q, 16) for q in range(9, 28)] + [(q, 32) for q in range(12, 26)])
)
UNCHOSEN_7 = tuple(sorted(set(ord_tables.PRODUCT) - set(CHOSEN_33)))
SHARED_LOADS_14 = tuple(range(12, 26))
CHOSEN_LOADS_19 = tuple(range(9, 28))
SHAPE_FROM_COMPACT5 = (0, 1, 2, 4, 5)


def build_choose_call_table():
    dp = [[1] * 10 for _ in range(20)]
    for nn in range(1, 20):
        for kk in range(1, 10):
            dp[nn][kk] = 1 + dp[nn - 1][kk - 1] + dp[nn - 1][kk]
    return {(nn, kk): dp[nn][kk] for nn in range(20) for kk in range(10)}


CHOOSE_CALL_TABLE = build_choose_call_table()


def mix_rank_choose_calls(cap_n, s):
    k, x, y, h, _w = s
    return (
        CHOOSE_CALL_TABLE[cap_n + 5, 5]
        + CHOOSE_CALL_TABLE[cap_n - k + 5, 5]
        + CHOOSE_CALL_TABLE[cap_n - k + 4, 4]
        + CHOOSE_CALL_TABLE[cap_n - k - x + 4, 4]
        + CHOOSE_CALL_TABLE[cap_n - k - x + 3, 3]
        + CHOOSE_CALL_TABLE[cap_n - k - x - y + 3, 3]
        + CHOOSE_CALL_TABLE[cap_n - k - x - y + 2, 2]
        + CHOOSE_CALL_TABLE[cap_n - k - x - y - h + 2, 2]
    )


def parse_ebank_from_src(src):
    """Parse all 234 sharedRawRankGroup groups (5,138 edges) directly from EBankDefs.lean."""
    text = (src / "Uniform2752FinalPProductEBankDefs.lean").read_text()
    body = text.split("def sharedRawRankGroup ", 1)[1].split("  | _, _, _, _ => []", 1)[0]
    edge_groups = {}
    for m in re.finditer(
        r"  \| (\d+), (\d+), (\d+), (\d+) => \[([^\]]*)\]", body, re.S
    ):
        sh, role, k, mm = int(m[1]), int(m[2]), int(m[3]), int(m[4])
        packs = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", m[5])]
        edge_groups[sh, role, k, mm] = cells.decode_group_packs(packs)
    return edge_groups


def parse_cell_defs_from_src(src, q, u):
    """Parse rawRad byte span, emitted rad dict, and scalar0 tuple from Cell{q}_{u}Defs.lean."""
    tag = f"{q}_{u}"
    text = (src / f"Uniform2752FinalPProductCell{tag}Defs.lean").read_text()
    marker = f"def rawRad{tag} "
    end_marker = f"def radLeaf{tag} "
    span = text.split(marker, 1)[1].split(end_marker, 1)[0]
    raw_rad_bytes = len((marker + span).encode())
    rad = defaultdict(int)
    b = k = 0
    for line in span.splitlines():
        if mat := re.fullmatch(r"  \| (\d+) =>", line):
            b = int(mat[1])
        elif mat := re.fullmatch(r"      \| (\d+) =>", line):
            k = int(mat[1])
        elif mat := re.fullmatch(r"          \| (\d+) => (0x[0-9a-f]+)", line):
            rad[b, k, int(mat[1])] = int(mat[2], 16)

    sc_part = text.split(f"def scalar0_{tag} ", 1)[1].split("  | _ => 0", 1)[0]
    scalar0 = [0] * (q + 1)
    for k_str, v_str in re.findall(r"\| (\d+) => (0x[0-9a-f]+)", sc_part):
        scalar0[int(k_str)] = int(v_str, 16)
    return raw_rad_bytes, rad, tuple(scalar0)


def parse_tgt33_from_src(src):
    """Parse all 33 (meanRoot, H2, feeRoot) exact rational triples from Uniform2752ColumnsTargets.lean."""
    text = (src / "Uniform2752ColumnsTargets.lean").read_text()
    body = text.split("def tgt33 ", 1)[1].split("  | _, _ =>", 1)[0]
    targets = {}
    for m in re.finditer(
        r"  \| (\d+), (\d+) => \((\d+/\d+), (\d+/\d+), (\d+/\d+)\)", body
    ):
        kv, iv = int(m[1]), int(m[2])
        u = 16 if kv == 0 else 32
        q = iv + 1
        targets[q, u] = (Fraction(m[3]), Fraction(m[4]), Fraction(m[5]))
    assert len(targets) == 33, len(targets)
    return targets


def eval_edge_groups_fast(edge_groups):
    """Precompile every SharedEBank edge with its base-2^144 reverse shift polynomial W_rev(e)."""
    compiled = {}
    num_edges = 0
    max_edge_tot_w = 0
    for key, grp in edge_groups.items():
        c_list = []
        for a, b, wts in grp:
            num_edges += 1
            tot_w = sum(wts)
            max_edge_tot_w = max(max_edge_tot_w, tot_w)
            nz_pairs = [(idx - 1, wts[idx]) for idx in range(1, 21) if wts[idx]]
            w_poly = sum(w << (144 * (19 - s_idx)) for s_idx, w in nz_pairs)
            c_list.append((a, b, wts[0], sum(wts[1:]), nz_pairs, w_poly))
        compiled[key] = tuple(c_list)
    return compiled, num_edges, max_edge_tot_w


def fast_guard_layer(q, supp11):
    """Compute j=11 guard page once per (k, x+y, h, w) representative."""
    gt = cells.cached_guard_table(q)
    kd_cache = {}
    v11 = {}
    pad11 = {}
    for s in supp11:
        k, x, y, h, w = s
        kd = (k, x + y, h, w)
        entry = kd_cache.get(kd)
        if entry is None:
            n = q - k - x - y - h
            dist = product.arrivals(h, w, n - w, True)
            den = (1 << 204) * ((2048 * 39) ** (n + h))
            lanes = tuple(
                -(-sum(a * b for a, b in zip(dist, lane)) // den)
                for lane in gt[k]
            )
            panel = sum(lanes[r] << (144 * (r - 1)) for r in range(1, 49))
            entry = (lanes, cells.pad_panel_72(lanes[0], panel))
            kd_cache[kd] = entry
        v11[s], pad11[s] = entry
    return v11, pad11, len(kd_cache)


def fast_step_layer(q, u, cap_n, j, supp_j, radius, compiled_edges, next_v, next_pad):
    """Compute block j via (k,x+y,h,w) offers, demanded-only cores, 51-lane j=3 core, and W_rev(e)."""
    sh, _ = product.block(j, u)
    mask48 = cells.PANEL_MASK
    ones48 = cells.PANEL_ONES
    mask67 = (1 << (144 * 67)) - 1
    mask70 = (1 << (144 * 70)) - 1
    mask51 = (1 << (144 * 51)) - 1
    ones51 = sum(1 << (144 * i) for i in range(51))

    kd_offers = {}
    demanded_cores = set()
    state_kd = {}
    for s in supp_j:
        k, x, y, h, w = s
        kd = (k, x + y, h, w)
        state_kd[s] = kd
        if kd not in kd_offers:
            pay, terms = product.offers(q, u, j, k, x, y, h, w, radius)
            dedup = Counter()
            for m, role, older, shift, wt in terms:
                dedup[m, role, older, shift] += wt
            kd_offers[kd] = (pay, tuple(terms), tuple(dedup.items()))
        for (m, role, older, _shift), _wt in kd_offers[kd][2]:
            demanded_cores.add((k, x, y, m, role, older))

    core_vals = {}
    poly_muls = 0
    small_shifts = 0
    edge_evals = 0
    max_j3_ctop = 0

    for core in demanded_cores:
        ck, cx, cy, cm, role, colder = core
        grp = compiled_edges.get((sh, role, ck, cm), ())
        edge_evals += len(grp)
        ctop = 0
        if j == 3:
            h51 = 0
            for a, b, flat_w, sh_w_sum, nz_pairs, w_poly in grp:
                ns = (ck + cm - a - b, cy + b, a, cx, colder)
                ntop = next_v[ns][0]
                npad = next_pad[ns]
                ctop += (flat_w + sh_w_sum) * ntop
                if len(nz_pairs) >= 4:
                    poly_muls += 1
                    sh51 = ((w_poly * (npad & mask70)) >> (144 * 19)) & mask51
                else:
                    small_shifts += len(nz_pairs)
                    sh51 = sum(w * ((npad >> (144 * s_idx)) & mask51) for s_idx, w in nz_pairs)
                h51 += flat_w * ntop * ones51 + sh51
            max_j3_ctop = max(max_j3_ctop, ctop)
            assert ctop < (1 << 144), (q, u, core)
            core_vals[core] = (ctop, h51)
        else:
            cpanel = 0
            for a, b, flat_w, sh_w_sum, nz_pairs, w_poly in grp:
                ns = (ck + cm - a - b, cy + b, a, cx, colder)
                ntop = next_v[ns][0]
                npad = next_pad[ns]
                ctop += (flat_w + sh_w_sum) * ntop
                if len(nz_pairs) >= 4:
                    poly_muls += 1
                    sh48 = ((w_poly * (npad & mask67)) >> (144 * 19)) & mask48
                else:
                    small_shifts += len(nz_pairs)
                    sh48 = sum(w * ((npad >> (144 * s_idx)) & mask48) for s_idx, w in nz_pairs)
                cpanel += flat_w * ntop * ones48 + sh48
            core_vals[core] = (ctop, cpanel)

    cur_v = {}
    cur_pad = {}
    max_step_top = 0
    dedup_terms_used = 0
    raw_terms_used = 0
    raw_choose_calls = 0

    for s in supp_j:
        k, x, y, _h, _w = s
        pay, raw_terms, dedup_items = kd_offers[state_kd[s]]
        raw_terms_used += len(raw_terms)
        dedup_terms_used += len(dedup_items)
        for m, role, older, _shift, _wt in raw_terms:
            raw_choose_calls += mix_rank_choose_calls(cap_n, (k, x, y, m, older))

        acc_top = pay
        acc_panel = pay * ones48
        if j == 3:
            for (m, role, older, shift), wt in dedup_items:
                ctop, h51 = core_vals[k, x, y, m, role, older]
                acc_top += wt * ctop
                acc_panel += wt * ((h51 >> (144 * shift)) & mask48)
        else:
            for (m, role, older, _shift), wt in dedup_items:
                ctop, cpanel = core_vals[k, x, y, m, role, older]
                acc_top += wt * ctop
                acc_panel += wt * cpanel

        max_step_top = max(max_step_top, acc_top)
        assert acc_top + (1 << 68) - 1 < (1 << 144), (q, u, j, s)
        out_top = (acc_top + (1 << 68) - 1) >> 68
        out_panel = ((acc_panel + cells.ROUND_68) >> 68) & cells.OUT_PANEL_MASK
        lanes = (out_top,) + tuple(
            (out_panel >> (144 * (r - 1))) & cells.SLOT_MASK for r in range(1, 49)
        )
        cur_v[s] = lanes
        cur_pad[s] = cells.pad_panel_72(out_top, out_panel)

    return {
        "v": cur_v,
        "pad": cur_pad,
        "kd_offers": len(kd_offers),
        "demanded_cores": len(demanded_cores),
        "edge_evals": edge_evals,
        "poly_muls": poly_muls,
        "small_shifts": small_shifts,
        "max_j3_ctop": max_j3_ctop,
        "max_step_top": max_step_top,
        "raw_terms": raw_terms_used,
        "dedup_terms": dedup_terms_used,
        "raw_choose_calls": raw_choose_calls,
        "core_vals_4": core_vals if j == 4 else None,
    }


def verify_tgt33_readouts(q, u, scalar0, v0_map, exp_tgt):
    """Verify exact rational equality against all 3 readouts (m, H2, f) of tgt33."""
    rho = product.REFUND
    a_wt = Fraction(1) if u == 16 else Fraction(15, 82)
    b_wt = Fraction(0) if u == 16 else Fraction(67, 82)
    mean_sum = h2_sum = fee_sum = Fraction(0)
    for kp in range(1, q + 1):
        w_root = Fraction(u * comb(q, kp) * ((u - 1) ** (q - kp)), u ** q)
        if kp > 8:
            l_const = Fraction(scalar0[kp], u * (1 << 244))
            mean_sum += w_root * l_const
            h2_sum += w_root * l_const
            fee_sum += w_root * l_const
        else:
            sc = Fraction(1, u * (rho ** (q - kp)) * (1 << 172))
            v0 = v0_map[kp, 0, 0, 0, 0]
            mean_sum += w_root * sc * v0[0]
            h2_sum += w_root * sc * (a_wt * v0[14] + b_wt * v0[15])
            fee_sum += w_root * sc * (a_wt * v0[16] + b_wt * v0[17])
    assert (mean_sum, h2_sum, fee_sum) == exp_tgt, (q, u)


def main():
    src = ROOT / "src"
    edge_groups = parse_ebank_from_src(src)
    compiled_edges, num_edges, max_edge_tot_w = eval_edge_groups_fast(edge_groups)
    assert len(edge_groups) == 234 and num_edges == 5138
    assert max_edge_tot_w < (1 << 68)
    tgt33 = parse_tgt33_from_src(src)

    unchosen_files = []
    for q, u in UNCHOSEN_7:
        unchosen_files.extend(sorted(src.glob(f"Uniform2752FinalPProductCell{q}_{u}*.lean")))
    for q in (7, 8):
        unchosen_files.extend(sorted(src.glob(f"Uniform2752FinalPProductGBankQ{q}*.lean")))
    unchosen_files.extend(sorted(src.glob("Uniform2752FinalPProductRootCostV4*.lean")))
    unchosen_bytes = sum(p.stat().st_size for p in unchosen_files)

    chosen_cell_files = []
    raw_rad_33_bytes = 0
    u32_shared_step_files = []
    j3_extra_b_files = []
    cell_defs = {}
    for q, u in CHOSEN_33:
        chosen_cell_files.extend(sorted(src.glob(f"Uniform2752FinalPProductCell{q}_{u}*.lean")))
        rb, rad_d, sc0 = parse_cell_defs_from_src(src, q, u)
        raw_rad_33_bytes += rb
        cell_defs[q, u] = (rad_d, sc0)
        if u == 32:
            for suf in ("StepC", "StepD1", "StepD", "StepE1", "StepE", "StepF1", "StepF", "StepG"):
                u32_shared_step_files.append(src / f"Uniform2752FinalPProductCell{q}_{u}{suf}.lean")
        for suf in ("StepB1b", "StepB2a", "StepB2"):
            j3_extra_b_files.append(src / f"Uniform2752FinalPProductCell{q}_{u}{suf}.lean")
    scalar_files = sorted(src.glob("Uniform2752FinalPProductScalarCells*.lean"))
    scalar_bytes = sum(p.stat().st_size for p in scalar_files)

    for q in CHOSEN_LOADS_19:
        for k, lanes49 in cells.cached_guard_table(q).items():
            for r in range(48):
                for t in range(5):
                    assert lanes49[r + 1][t] <= lanes49[r][t], (q, k, t, r)

    for q in SHARED_LOADS_14:
        rad16, _ = cell_defs[q, 16]
        rad32, _ = cell_defs[q, 32]
        for j in range(4, 11):
            for k in range(min(q, 8) + 1):
                for m in range(q - k + 1):
                    assert rad16.get((j, k, m), 0) == rad32.get((j, k, m), 0), (q, j, k, m)

    max_step_top = 0
    max_bank_top = 0
    max_j3_ctop = 0
    guard_kd_profiles_19 = 0

    base_contract_evals = 0
    base_edge_evals = 0
    base_shift_ops = 0
    base_offer_calls = 0
    base_term_lookups = 0
    base_step_lane_checks = 0
    base_wf_field_reads = 0
    base_guard_arrival_calls = 0
    base_choose_whnf_calls = 0

    post_contract_evals = 0
    post_edge_evals = 0
    post_poly_edge_muls = 0
    post_small_shift_ops = 0
    post_offer_kd_calls = 0
    post_dedup_term_lookups = 0
    active_core_total = 0
    demanded_core_total = 0

    shared_cache_16 = {}
    for q, u in sorted(CHOSEN_33, key=lambda c: (c[0], c[1])):
        cap_n = min(q, 9)
        all_states = cells.gen_states_for_cap(cap_n)
        supp_by_j = {j: [s for s in all_states if cells.supported(q, j, s)] for j in range(12)}
        radius, scalar0 = cell_defs[q, u]
        shift_mask3 = cells.shift_mask3_for_cell(q, u)

        for j in range(12):
            base_wf_field_reads += len(supp_by_j[j]) * 120
        base_guard_arrival_calls += len(supp_by_j[11]) * 49

        v_layers = {}
        pad_layers = {}
        if u == 16:
            v11, pad11, kd11 = fast_guard_layer(q, supp_by_j[11])
            guard_kd_profiles_19 += kd11
            v_layers[11], pad_layers[11] = v11, pad11
        else:
            v_layers[11], pad_layers[11] = shared_cache_16[q]["v"][11], shared_cache_16[q]["pad"][11]

        max_bank_top = max(max_bank_top, max(v[0] for v in v_layers[11].values()))

        layer_stats_16 = {}
        for j in range(10, -1, -1):
            sh, _ = product.block(j, u)
            shared_with_16 = u == 32 and q in SHARED_LOADS_14 and j >= 5
            shared_cbank4 = u == 32 and q in SHARED_LOADS_14 and j == 4

            shifts_j = [sh3 for sh3 in range(4) if (shift_mask3 >> sh3) & 1] if j == 3 else [0]
            active_cores_j = 0
            for cs in all_states:
                ck, cx, cy, cm, colder = cs
                for role in range(3):
                    if cells.active_contract(q, cap_n, shift_mask3, j, ck, cx, cy, cm, role, colder, shifts_j[0]):
                        active_cores_j += 1
                        grp = compiled_edges.get((sh, role, ck, cm), ())
                        n_sh = len(shifts_j)
                        base_contract_evals += n_sh
                        base_edge_evals += n_sh * len(grp)
                        for a, b, _fw, _sw, nz_pairs, _wp in grp:
                            ns = (ck + cm - a - b, cy + b, a, cx, colder)
                            base_choose_whnf_calls += n_sh * mix_rank_choose_calls(cap_n, ns)
                            base_shift_ops += n_sh * len(nz_pairs)

            base_offer_calls += len(supp_by_j[j])
            base_step_lane_checks += len(supp_by_j[j]) * 49

            if shared_with_16:
                st16_j = shared_cache_16[q]["stats"][j]
                v_layers[j] = shared_cache_16[q]["v"][j]
                pad_layers[j] = shared_cache_16[q]["pad"][j]
                base_term_lookups += st16_j["raw_terms"]
                base_choose_whnf_calls += st16_j["raw_choose_calls"]
                continue

            res = fast_step_layer(
                q, u, cap_n, j, supp_by_j[j], radius, compiled_edges,
                v_layers[j + 1], pad_layers[j + 1],
            )
            v_layers[j] = res["v"]
            pad_layers[j] = res["pad"]
            layer_stats_16[j] = res

            max_step_top = max(max_step_top, res["max_step_top"])
            max_j3_ctop = max(max_j3_ctop, res["max_j3_ctop"])
            max_bank_top = max(max_bank_top, max(v[0] for v in res["v"].values()))

            base_term_lookups += res["raw_terms"]
            base_choose_whnf_calls += res["raw_choose_calls"]
            post_offer_kd_calls += res["kd_offers"]
            post_dedup_term_lookups += res["dedup_terms"]

            if not shared_cbank4:
                active_core_total += active_cores_j
                demanded_core_total += res["demanded_cores"]
                post_contract_evals += res["demanded_cores"]
                post_edge_evals += res["edge_evals"]
                post_poly_edge_muls += res["poly_muls"]
                post_small_shift_ops += res["small_shifts"]
            else:
                c4_16 = shared_cache_16[q]["stats"][4]["core_vals_4"]
                assert set(res["core_vals_4"]) == set(c4_16), q
                for core_k, val32 in res["core_vals_4"].items():
                    assert c4_16[core_k] == val32, (q, core_k)

        if u == 16 and q in SHARED_LOADS_14:
            shared_cache_16[q] = {"v": v_layers, "pad": pad_layers, "stats": layer_stats_16}

        verify_tgt33_readouts(q, u, scalar0, v_layers[0], tgt33[q, u])

    base_scalar_pairs = 0
    seldiag_scalar_pairs = 0
    distinct_rate_n = set()
    for q, u in CHOSEN_33:
        for b in range(11):
            a_num, a_den = (
                (0, 1) if b == 0 else
                (u, u - 1) if b <= 2 else
                (2 * (u - 1) + 1, 2 * (u - 1)) if b == 3 else
                (32 * (u - 1) + 1, 32 * (u - 1)) if b == 4 else (1, 1)
            )
            for kp in range(q + 1):
                n_rem = q - kp
                distinct_rate_n.add((a_num, a_den, n_rem))
                base_scalar_pairs += (n_rem + 1) * sum(
                    (w + 1) * (n_rem - w + 1) for w in range(n_rem + 1)
                )
                seldiag_scalar_pairs += ((n_rem + 1) ** 2 * (n_rem + 2)) // 2
    shared_cmat_pairs = sum(
        ((n_rem + 1) ** 2 * (n_rem + 2)) // 2 for (_an, _ad, n_rem) in distinct_rate_n
    )

    lines = [
        f"unchosen_7_retirement: files={len(unchosen_files)} bytes={unchosen_bytes}",
        f"chosen_33_inventory: cell_files={len(chosen_cell_files)} raw_rad_bytes={raw_rad_33_bytes} scalar_files={len(scalar_files)} scalar_bytes={scalar_bytes}",
        f"c1a_width_share_14_loads: u32_shared_files={len(u32_shared_step_files)} u32_shared_bytes={sum(p.stat().st_size for p in u32_shared_step_files)}",
        f"c1b_j3_51lane_and_choose: extra_b_files={len(j3_extra_b_files)} extra_b_bytes={sum(p.stat().st_size for p in j3_extra_b_files)} max_j3_ctop_bits={max_j3_ctop.bit_length()} choose_whnf_calls={base_choose_whnf_calls}",
        f"c1c_rounded_eq_and_guard: max_step_top_bits={max_step_top.bit_length()} max_bank_top_bits={max_bank_top.bit_length()} max_edge_tot_w_bits={max_edge_tot_w.bit_length()} wf_reads={base_wf_field_reads}->0 step_lane_checks={base_step_lane_checks}->0 guard_arrivals={base_guard_arrival_calls}->{guard_kd_profiles_19}",
        f"c1d_contracts_and_offers: contracts={base_contract_evals}->{post_contract_evals} edges={base_edge_evals}->{post_edge_evals} shift_ops={base_shift_ops}->(poly_muls={post_poly_edge_muls}+small_shifts={post_small_shift_ops}) offers={base_offer_calls}->{post_offer_kd_calls} terms={base_term_lookups}->{post_dedup_term_lookups} demanded_ratio={demanded_core_total}/{active_core_total}",
        f"c1e_scalar_cmat: selpair_calls={base_scalar_pairs}->seldiag={seldiag_scalar_pairs}->shared7={shared_cmat_pairs} distinct_rate_n={len(distinct_rate_n)} literal_rad_plus_valT_bytes={raw_rad_33_bytes + scalar_bytes}",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
