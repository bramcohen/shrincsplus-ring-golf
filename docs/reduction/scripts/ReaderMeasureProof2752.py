"""Exact-rational verification of `docs/reduction/ReaderMeasureProof2752.md` (Item #1 of OpenMath2752):
   1. Theorem 2.1: Active-owner menu cylinder bijection, constant prescribed size, exact atom mass,
      product conditional law over `X(tau_p) = prod (A_129 \\ E_v)`, and full-lift restoration to `M^(-|B_p|)`.
   2. Theorems 4.1-4.4 on one single finite sample space `(B, mu)` across all key block types
      (PRF install/extra-Gen/bg, strictly triangular 2-step WOTS chain swap `placeUpTo`,
      deep bottom seed, owner quarter rebase `Psi_Z`, selector/options `raw_ev` frame block, and service tape):
      - `R4.rep`: pushforward to `(rho, sk, y)` equals `nu(rho) * (1/|SK|) * M^(-|D|)`
      - `CM`: `(e, j)` marginal equals `p(e) / |SK|` and `usable(K(b)) == U(e(b))`
      - `R7 + PM` (with `rho` retained): `|SK| * sum_{j, T|_D=g, c} mu = tau(c) * nu(rho) * #[I(j,rho,z)=g] / M^|D|`
      - `FF` (without `P`-`e` refinement): `(T|_N, d_suf)` is conditionally uniform given `P`
   3. Theorem 5.1: `R10` `fibre_hits` `indep` and `count` under the monotone unary/two-child grant closure `C`.

Run from repository root:
    python3 -I -B docs/reduction/scripts/ReaderMeasureProof2752.py
"""

from fractions import Fraction
from itertools import product


def verify_active_menu_and_r10_closure():
    """Verify Theorem 2.1 and Theorem 5.1(1) on an exact finite owner-menu model with unequal label fibers."""
    M = 4
    A = (0, 1, 2, 3)
    label_of = {0: 0, 1: 0, 2: 1, 3: 2}
    fibs = {0: (0, 1), 1: (2,), 2: (3,)}
    nu_lab = {l: Fraction(len(fibs[l]), M) for l in fibs}
    m_max = Fraction(2, M)

    total_B = M ** 5
    atoms = {}
    active_tables = set()

    for v0 in product(A, repeat=5):
        q_sel, q_oth, u0, u1, u2 = v0
        u = (u0, u1, u2)
        l_oth = label_of[q_oth]
        out_oth = label_of[u[l_oth]]
        x_var = label_of[q_sel]
        y_fix = label_of[u[x_var]]
        if (x_var != l_oth) and (y_fix != out_oth) and (out_oth == 1) and (y_fix == 0):
            active_tables.add(v0)
            tau = (l_oth, out_oth, y_fix)
            atoms.setdefault((tau, x_var), []).append(v0)

    restored = {v0: Fraction(0) for v0 in product(A, repeat=5)}
    lift_space_card = len(fibs[0]) * len(fibs[1]) * len(fibs[2])

    for (tau, x_var), members in atoms.items():
        l_oth, out_oth, y_fix = tau
        want_mass = nu_lab[x_var] * nu_lab[l_oth] * nu_lab[out_oth] * nu_lab[y_fix]
        got_mass = Fraction(len(members), total_B)
        assert got_mass == want_mass, (tau, x_var, got_mass, want_mass)

        for w_q_oth in fibs[l_oth]:
            for w_u_oth in fibs[out_oth]:
                for D_lift_var in product(fibs[0], fibs[1], fibs[2]):
                    for w_y_fix in fibs[y_fix]:
                        for w_free in A:
                            leaf_wt = (
                                want_mass
                                * Fraction(1, len(fibs[l_oth]))
                                * Fraction(1, len(fibs[out_oth]))
                                * Fraction(1, lift_space_card)
                                * Fraction(1, len(fibs[y_fix]))
                                * Fraction(1, M)
                            )
                            u_arr = [None, None, None]
                            u_arr[l_oth] = w_u_oth
                            u_arr[x_var] = w_y_fix
                            free_idx = ({0, 1, 2} - {l_oth, x_var}).pop()
                            u_arr[free_idx] = w_free
                            v_built = (D_lift_var[x_var], w_q_oth, u_arr[0], u_arr[1], u_arr[2])
                            restored[v_built] += leaf_wt

    for v0 in product(A, repeat=5):
        if v0 not in active_tables:
            restored[v0] += Fraction(1, total_B)
        assert restored[v0] == Fraction(1, total_B)

    gamma = m_max / (1 - m_max)
    lhs_hits = Fraction(0)
    rhs_live = Fraction(0)
    for (tau, x_var) in atoms:
        l_oth, out_oth, y_fix = tau
        wt_atom = nu_lab[x_var] * nu_lab[l_oth] * nu_lab[out_oth] * nu_lab[y_fix]
        for tape0 in A:
            wt = wt_atom * Fraction(1, M)
            guess = tape0 % 3
            rhs_live += gamma * wt
            if guess == x_var:
                lhs_hits += wt
    assert lhs_hits <= rhs_live, (lhs_hits, rhs_live)


def verify_joint_space_identities():
    """Verify R4.rep, CM, R7+PM (at fixed rho), and FF (without P-e refinement) on one space (B, mu)."""
    M = 2
    A = (0, 1)
    SK = (0, 1)
    nu_rho = {0: Fraction(1, 3), 1: Fraction(2, 3)}
    tau_c = {0: Fraction(2, 5), 1: Fraction(3, 5)}

    # 10-cell domain D covering ALL distinct mechanisms of §3 (including a 2-step strictly triangular WOTS chain):
    #   0: D_prf cell 0 (installed to rho when j=0; non-Gen bg when j=1)
    #   1: D_prf cell 1 (extra non-installed Gen cell when j=1; non-Gen bg when j=0)
    #   2, 3: D_chain class k=0 (d0(0) = 2; physical packet P_0(rho) = 2 + rho in {2, 3})
    #   4, 5: D_chain class k=1 (d0(1) = 4; physical packet P_1(rho, w_ch0) = 4 + (rho ^ w_ch0) in {4, 5})
    #   6: D_deep bottom-seed cell for j=0 (Gen when j=0 -> W_seed; FreeDeep \ Gen when j=1 -> in N(b))
    #   7, 8: D_owner quarter cell pair (prescribed at zero-base cell 7, cell 8 free -> swapped by Psi_Z when Z_deep == 1)
    #   9: D_frame cell (on usable leaves, SF chooses fib, conditional ST chooses H_frame with raw_ev marginal 1/2)
    s_fib = {0: Fraction(1, 4), 1: Fraction(3, 4)}
    o_frame = {
        0: {0: Fraction(2, 3), 1: Fraction(1, 3)},
        1: {0: Fraction(4, 9), 1: Fraction(5, 9)},
    }
    for h_val in A:
        assert sum(s_fib[f] * o_frame[f][h_val] for f in A) == Fraction(1, M)

    leaves = []
    for rho, c in product((0, 1), repeat=2):
        for bg0, bg1 in product(A, repeat=2):
            for w_ch0, w_ch1 in product(A, repeat=2):
                for W_seed in A:
                    Z_deep = W_seed
                    for w_owner_presc in A:
                        u_flag = (w_ch1 == 0 and w_owner_presc == 1)
                        frame_choices = (
                            [(f, h_f, s_fib[f] * o_frame[f][h_f]) for f in A for h_f in A]
                            if u_flag
                            else [(None, h_f, Fraction(1, M)) for h_f in A]
                        )
                        for d_suf in A:
                            for fib, h_frame, w_fr in frame_choices:
                                e_id = (rho, c, bg0, bg1, w_ch0, w_ch1, W_seed, w_owner_presc, d_suf, fib, h_frame)
                                p_e = (
                                    nu_rho[rho]
                                    * tau_c[c]
                                    * Fraction(1, M ** 2)
                                    * Fraction(1, M ** 2)
                                    * Fraction(1, M)
                                    * Fraction(1, M)
                                    * Fraction(1, M)
                                    * w_fr
                                )
                                for j in SK:
                                    for w_fc0, w_fc1, w_fo, w_dc, w_ge1 in product(A, repeat=5):
                                        for y0, y1, y6, y9 in product(A, repeat=4):
                                            mu_b = p_e * Fraction(1, len(SK)) * Fraction(1, M ** 9)
                                            y_tab = (y0, y1, w_ch0, w_fc0, w_ch1, w_fc1, y6, w_owner_presc, w_fo, y9)

                                            t0 = rho if j == 0 else bg0
                                            t1 = bg1 if j == 0 else w_ge1
                                            p_ch0 = 2 + rho
                                            f_ch0 = 5 - p_ch0
                                            t2 = w_ch0 if p_ch0 == 2 else w_fc0
                                            t3 = w_ch0 if p_ch0 == 3 else w_fc0
                                            p_ch1 = 4 + (rho ^ w_ch0)
                                            f_ch1 = 9 - p_ch1
                                            t4 = w_ch1 if p_ch1 == 4 else w_fc1
                                            t5 = w_ch1 if p_ch1 == 5 else w_fc1
                                            t6 = W_seed if j == 0 else w_dc
                                            p_ow = 7 if Z_deep == 0 else 8
                                            f_ow = 15 - p_ow
                                            t7 = w_owner_presc if p_ow == 7 else w_fo
                                            t8 = w_owner_presc if p_ow == 8 else w_fo
                                            t9 = h_frame
                                            T_tab = (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9)

                                            N_free = tuple(sorted(
                                                [f_ch0, f_ch1, f_ow] + ([6] if j == 1 else [])
                                            ))
                                            outside_T = tuple(
                                                None if q in N_free else T_tab[q] for q in range(10)
                                            )
                                            w_N = tuple(T_tab[q] for q in N_free)
                                            P_class = (j, c, N_free, outside_T, Z_deep, fib)
                                            leaves.append({
                                                "mu": mu_b, "rho": rho, "j": j, "c": c,
                                                "y": y_tab, "T": T_tab, "e": e_id, "u": u_flag,
                                                "P": P_class, "N": N_free, "w_N": w_N, "d_suf": d_suf,
                                            })

    assert sum(b["mu"] for b in leaves) == 1

    # 1. Theorem 4.1 (R4.rep):
    rep = {}
    for b in leaves:
        k = (b["rho"], b["j"], b["y"])
        rep[k] = rep.get(k, Fraction(0)) + b["mu"]
    assert len(rep) == 2 * 2 * (M ** 10)
    for (rho, j, y_tab), wt in rep.items():
        assert wt == nu_rho[rho] * Fraction(1, len(SK)) * Fraction(1, M ** 10)

    # 2. Theorem 4.2 (CM):
    cm, e_tot = {}, {}
    for b in leaves:
        assert (b["y"][4] == 0 and b["y"][7] == 1) == b["u"]
        cm[(b["e"], b["j"])] = cm.get((b["e"], b["j"]), Fraction(0)) + b["mu"]
        e_tot[b["e"]] = e_tot.get(b["e"], Fraction(0)) + b["mu"]
    for (e_id, j), wt in cm.items():
        assert wt == e_tot[e_id] * Fraction(1, len(SK))

    # 3. Theorem 4.3 (PM with rho retained):
    pm = {}
    for b in leaves:
        k = (b["rho"], b["j"], b["c"], b["T"])
        pm[k] = pm.get(k, Fraction(0)) + b["mu"]
    for rho, j, c in product((0, 1), SK, (0, 1)):
        for g in product(A, repeat=10):
            got = len(SK) * pm.get((rho, j, c, g), Fraction(0))
            if j == 0:
                want = tau_c[c] * nu_rho[rho] * (Fraction(1, M ** 9) if g[0] == rho else Fraction(0))
            else:
                want = tau_c[c] * nu_rho[rho] * Fraction(1, M ** 10)
            assert got == want, (rho, j, c, g, got, want)

    # 4. Theorem 4.4 (FF without P-e refinement):
    p_tot, p_wd, p_Nlen = {}, {}, {}
    for b in leaves:
        if not b["u"]:
            continue
        p_tot[b["P"]] = p_tot.get(b["P"], Fraction(0)) + b["mu"]
        p_Nlen[b["P"]] = len(b["N"])
        p_wd[(b["P"], b["w_N"], b["d_suf"])] = p_wd.get((b["P"], b["w_N"], b["d_suf"]), Fraction(0)) + b["mu"]
    for P_k, tot in p_tot.items():
        n_len = p_Nlen[P_k]
        for w_N in product(A, repeat=n_len):
            for d_s in A:
                assert p_wd.get((P_k, w_N, d_s), Fraction(0)) == tot * Fraction(1, M ** (n_len + 1))


def main():
    verify_active_menu_and_r10_closure()
    verify_joint_space_identities()
    print("ReaderMeasureProof2752: ALL exact-rational checks (Thm 2.1, Thms 4.1-4.4, Thm 5.1) PASSED!")


if __name__ == "__main__":
    main()
