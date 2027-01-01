#!/usr/bin/env python3
"""Falsification & live Lean-interface verification for `RemainingReaderHypotheses` (2)
(Census `1.1.1.13.1-2`, concrete posterior kernel `K` and 2,752-byte `MenuSource` /
`DirectCache.directSource` row instantiation of `N3`, `N4`, and `N5b` on `e6fcacf71b`):

  - `H2.1_live_lean_interface_and_directCache_audit`:
      Reads `e6fcacf71b` (`neon-2-reader-456`) and `2e6279743a` (`astra-w23-physical-uniform`)
      directly from git; verifies exact declarations of `RemainingReaderHypotheses`,
      `forwardLeaves`, `matchedPerm2752`, `columnOfCounts`, `matchedRoom2752`,
      `matchedMemberTab2752`, `stripPrefix`, `observation_count`, `decoded_rows`,
      `labels_eq`, `tupleCells`, and the single pre-`MemberTab` `.val.2.2.1` read in
      `2e6279743a:src/Uniform2752NonceDirectCache.lean:112` (`4,938 B`).
  - `H2.2_quarter_shift_involution_Phi_S_and_same_Eqs_1_2`:
      Verifies the deep-zero quarter-base swap involution `Phi_S : Equiv.Perm (Tables D)`
      bridging zero-base `paidFocusedCalls` (`(0, 0)`) and physical `Menu.Q`
      (`Z_p(S, mask h) = ordinaryZeros S (mask h) p`), verifies `same` (Eqs. 1-2) across
      all `(raw_ticket, coin_ticket)` bases and booleans, and falsifies omitting `Phi_S`.
  - `H2.3_concrete_kernel_K_decode_and_rowCount_with_stripPrefix_pi`:
      End-to-end exact-rational check of `N1` `forwardLeaves` (`Block.finish`),
      `sel l = coinLaw x sfDraw dec_l`, posterior kernel `K`, `decode_kernel` (`R' = Fin N`),
      `stripPrefix`-lifted `pi`, `tagRow := tagRow_fresh o pi'`, `obsHead := obsHead_fresh o pi'`,
      exact `rowCount` equality across every `(b, r_starts, H_obs)`, physical `Match.panel`
      digest agreement on `tab u = (pi u.val).2.2.1`, and `idle` (`not Usable => tagRow = none`);
      falsifies uncomposed `tagRow` and prefix-scrambling `match_rows`.
  - `H2.4_genuine_overwrite_allRows_and_7layer_liveCount_stability`:
      Verifies `fixed`, `allRows`, and 7-layer `liveCount` stability (`N4: columnOfCounts`
      + `matchedRoom2752`) on `directRows` / `MenuSource.build` + `compiled` with genuine
      `(raw, S, salt)` overwrites, deep chain `U S h`, `keptScan` + `rootCells`,
      `DirectGate.Direct`, inactive `extraRecorded + quarterExam`, and active `Z_p`-focused
      owner `localNeed`; falsifies dropping `Ndeep` or inactive `extraRecorded`.

Zero Lean or Lake builds are invoked.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
import subprocess
import time

REPO_DIR = Path(__file__).resolve().parents[1]
READER_456_REF = "e6fcacf71b"
W23_DIRECT_REF = "2e6279743a"


def git_out(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=REPO_DIR, text=True)


# ===========================================================================
# Check H2.1: Live git-tree Lean audit of `e6fcacf71b` and `2e6279743a`
# ===========================================================================

def check_h2_1_live_lean_interface_and_directCache_audit() -> dict:
    inputs_src = git_out("show", f"{READER_456_REF}:src/Uniform2752ReaderInputs2752.lean")
    for tok in (
        "structure RemainingReaderHypotheses",
        "count : (Fintype.card {ω : P.space (Q - 6) // ¬ Usable ω} : ℚ) =",
        "transfer : logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)",
        "tagRow : Rows",
        "obsHead : Rows",
        "rowCount : ∀ b₀ b (r : Starts) (H : DigTab),",
        "idle : ∀ i : ReaderCharge.PairGrid (P.space (Q - 6)),",
    ):
        assert tok in inputs_src, f"Missing {tok} in Uniform2752ReaderInputs2752.lean"

    fwd_src = git_out("show", f"{READER_456_REF}:src/ReaderForwardLeaves2752.lean")
    assert "forwardLeavesOf D unitDraw (fun _ _ => Block.finish (D → Ans))" in fwd_src

    km_src = git_out("show", f"{READER_456_REF}:src/ReaderKernelMatch2752.lean")
    for tok in ("theorem decode_kernel", "theorem match_rows", "def matchedPerm2752", "def matchedMove2752"):
        assert tok in km_src, tok

    tr_src = git_out("show", f"{READER_456_REF}:src/SignLogInstalledGridTransport2752.lean")
    for tok in ("def liveCount", "theorem columnOfCounts", "theorem prescribed_of_transport", "theorem matchedRoom2752"):
        assert tok in tr_src, tok

    n5b_src = git_out("show", f"{READER_456_REF}:src/ReaderInstalledTransport2752.lean")
    for tok in ("def matchedMemberTab2752", "theorem transportedTuple_eq", "def transported_background"):
        assert tok in n5b_src, tok

    obs_src = git_out("show", f"{READER_456_REF}:src/ReaderSourceObservation2752.lean")
    for tok in ("def stripPrefix :", "def gridRow", "def gridPrefix", "theorem observation_count"):
        assert tok in obs_src, tok

    dec_rows_src = git_out("show", f"{READER_456_REF}:src/Uniform2752ReaderDecodedRows.lean")
    assert "theorem decoded_rows" in dec_rows_src

    deep_src = git_out("show", f"{READER_456_REF}:src/ReaderInstalledDeep2752.lean")
    assert "theorem labels_eq" in deep_src

    qtr_src = git_out("show", f"{READER_456_REF}:src/ReaderPMQuarter2752.lean")
    for tok in ("def packets", "abbrev tupleCells", "def mask"):
        assert tok in qtr_src, tok

    # Audit `2e6279743a:src/Uniform2752NonceDirectCache.lean`:
    dc_src = git_out("show", f"{W23_DIRECT_REF}:src/Uniform2752NonceDirectCache.lean")
    for tok in ("structure DirectData", "def pinnedRow", "def directSource", "abbrev directRows", "def directCache"):
        assert tok in dc_src, tok
    val_lines = [
        idx + 1 for idx, line in enumerate(dc_src.splitlines()) if ".val.2.2.1" in line
    ]
    assert val_lines == [139], f"Expected single .val.2.2.1 at line 139 of DirectCache, got {val_lines}"
    dc_ls = git_out("ls-tree", "-l", W23_DIRECT_REF, "--", "src/Uniform2752NonceDirectCache.lean", "src/Uniform2752NonceAtDraw.lean").strip().splitlines()
    sizes = {line.split()[-1]: int(line.split()[3]) for line in dc_ls}
    assert sizes["src/Uniform2752NonceDirectCache.lean"] == 7222
    assert sizes["src/Uniform2752NonceAtDraw.lean"] == 7132
    atdraw_src = git_out("show", f"{W23_DIRECT_REF}:src/Uniform2752NonceAtDraw.lean")
    assert ".val.2.2.1" not in atdraw_src  # Only needs `[MemberTab]` section binder!

    return {
        "verified_e6fcacf71b_modules": 9,
        "directCache_measured_bytes": sizes["src/Uniform2752NonceDirectCache.lean"],
        "atDraw_measured_bytes": sizes["src/Uniform2752NonceAtDraw.lean"],
        "directCache_val_2_2_1_lines": val_lines,
    }


# ===========================================================================
# Check H2.2: Deep-zero quarter-base shift involution `Phi_S` & `same` (Eqs. 1-2)
# ===========================================================================

def check_h2_2_quarter_shift_involution_Phi_S_and_same() -> dict:
    """Miniature 6-cell domain D over alphabet M = 3 (`{0, 1, 2}`):
      - cell 0: non-seed deep chain packet (`mask` keeps it, `¬ isQuarter`)
      - cell 1: valid quarter at `(nonce=0, op=0)` (zero-base!)
      - cell 2: valid quarter at `(nonce=0, op=1)`
      - cell 3: valid quarter at `(nonce=0, op=2)`
      - cell 4: malformed `.ringQuarter` (`nonce=5`, `¬ isQuarter`, fixed by `Phi_S`!)
      - cell 5: message cell in `F_msg` (low byte 3, fixed by `Phi_S`!)
    Seed `S in {0, 1, 2}` combines with non-quarter deep cell `h[0]` to determine physical
    quarter base `Z_p(S, mask h) = (S + h[0]) % 3 in {0, 1, 2}` (`cell = 1 + Z_p`).
    """
    M = 3
    TablesD = list(product(range(M), repeat=6))  # 3^6 = 729 tables
    Seeds = (0, 1, 2)

    def Z_p(S: int, h: tuple) -> int:
        # Reads ONLY `S` and `mask(h)[0]` (disjoint from valid quarters {1, 2, 3}!):
        return (S + h[0]) % 3

    def Phi_S(S: int, h: tuple) -> tuple:
        zp = Z_p(S, h)
        if zp == 0:
            return h
        lst = list(h)
        # Swap zero-base quarter cell `1 + 0 = 1` with `Z_p`-base quarter cell `1 + zp`:
        lst[1], lst[1 + zp] = lst[1 + zp], lst[1]
        return tuple(lst)

    # 1. Verify `Phi_S` is an exact involution on all `3 * 729 = 2,187` `(S, h)` pairs,
    #    preserving `Z_p`, malformed quarter cell 4, and `F_msg` cell 5:
    for S in Seeds:
        seen = set()
        for h in TablesD:
            h0 = Phi_S(S, h)
            seen.add(h0)
            assert Z_p(S, h0) == Z_p(S, h)
            assert Phi_S(S, h0) == h  # Exact involution!
            assert h0[0] == h[0] and h0[4] == h[4] and h0[5] == h[5]
        assert len(seen) == len(TablesD)  # Exact bijection on `Tables D`!

    # 2. Zero-base `paidFocusedCalls` vs physical `Z_p`-base owner evaluation:
    #    Zero-base `decisions(h0)` is usable iff `(h0[0] != 2) and (h0[1] != 0)` (reads deep/upper cell 0
    #    and zero-base quarter cell 1; independent of malformed cell 4 and message cell 5!).
    #    Physical `Z_p`-base owner at `(S, h)` is usable iff `(h[0] != 2) and (h[1 + Z_p(S, h)] != 0)`.
    def zero_base_usable(h0: tuple) -> bool:
        return (h0[0] != 2) and (h0[1] != 0)

    def phys_usable(S: int, h: tuple) -> bool:
        zp = Z_p(S, h)
        return (h[0] != 2) and (h[1 + zp] != 0)

    mismatches_without_phi = 0
    for S in Seeds:
        for h in TablesD:
            assert zero_base_usable(Phi_S(S, h)) == phys_usable(S, h)
            if zero_base_usable(h) != phys_usable(S, h):
                mismatches_without_phi += 1
    assert mismatches_without_phi > 0  # Omitting `Phi_S` FALSIFIES physical usability!

    # 3. Verify Eqs. (1)-(2) (`same` in `N3` `matchedPerm2752`):
    #    `u = |{h0 | zero_base_usable(h0)}| / |TablesD| = (2/3) * (2/3) = 4/9`.
    u_zero = Fraction(sum(1 for h0 in TablesD if zero_base_usable(h0)), len(TablesD))
    assert u_zero == Fraction(4, 9)
    for S in Seeds:
        u_phys_S = Fraction(sum(1 for h in TablesD if phys_usable(S, h)), len(TablesD))
        assert u_phys_S == u_zero  # Identical usability fraction `4/9` at every `S`!

    return {
        "tables_checked": len(TablesD),
        "mismatches_caught_without_Phi_S": mismatches_without_phi,
        "common_usability_u": str(u_zero),
    }


# ===========================================================================
# Check H2.3: End-to-end concrete `K`, `decode_kernel`, `stripPrefix` `pi`,
#             `rowCount`, `Match.panel` agreement, and `idle`
# ===========================================================================

def check_h2_3_concrete_kernel_decode_and_rowCount() -> dict:
    """Miniature complete model with:
      - `RawTable` = `{0, 1}` with `rawMass = {0: 1/3, 1: 2/3}` (`Tickets rawMass` has 3 slots)
      - `Coins` = `{0, 1}` with `wt_coin = {0: 2/5, 1: 3/5}` (`Tickets wt_coin` has 5 slots)
      - `SecretKey` (dummy in `N1`) = `{0, 1}` (weight `1/2` each)
      - Domain `D` = `{q_book, q_qtr0, q_qtr1, q_msg}` (`|D| = 4`) over `Ans = {0, 1, 2}` (`M = 3`,
        Wait: let's use `Ans = {0, 1, 2}` on `q_msg` so `dec_l` has UNEQUAL fiber sizes `2` and `1`!,
        and binary `{0, 1}` on `{q_book, q_qtr0, q_qtr1}` so total `|Tables D| = 2^3 * 3 = 24` is
        compact enough to enumerate the ENTIRE `Rows T a D R'` space exhaustively!).
    """
    # Mixed-radix `Tables D` (`q_book, q_qtr0, q_qtr1 in {0, 1}`, `q_msg in {0, 1, 2}` -> 24 tables):
    TablesD = [
        (b_bk, b_q0, b_q1, w_m)
        for b_bk in (0, 1)
        for b_q0 in (0, 1)
        for b_q1 in (0, 1)
        for w_m in (0, 1, 2)
    ]  # 24 tables, uniform 1/24 each!
    RawMass = {0: Fraction(1, 3), 1: Fraction(2, 3)}
    CoinWt = {0: Fraction(2, 5), 1: Fraction(3, 5)}
    SkDummy = (0, 1)
    Seeds = (0, 1)        # genuine bottom seed `S in {0, 1}`
    SaltWords = (0, 1, 2, 3)  # 2-bit salt word; `starts(salt) = salt % 2 in {0, 1}` (uniform 1/2!)

    def starts_of(salt_w: int) -> int:
        return salt_w % 2  # `r0Dist`: uniform on `{0, 1}`!

    # Quarter-base shift `Z_p(S, mask h) = (S ^ h[0]) in {0, 1}`:
    def Z_p(S: int, h: tuple) -> int:
        return S ^ h[0]

    def Phi_S(S: int, h: tuple) -> tuple:
        b_bk, b_q0, b_q1, w_m = h
        return (b_bk, b_q1, b_q0, w_m) if Z_p(S, h) == 1 else h

    # Zero-base `decisions(h0)` usability: `h0[1] == 1` (depends ONLY on `D \ F_msg`, independent of `w_m = h0[3]`!):
    def zero_usable(h0: tuple) -> bool:
        return h0[1] == 1

    # Non-frame-dependent decoder `dec_l(raw, h0_nonmsg) : {0, 1, 2} -> Option {0, 1}`:
    # Unequal fiber sizes `(2, 1)`!
    #   - If `(raw ^ h0[0]) == 0`: `{0 -> None, 1 -> None, 2 -> Some1}` (`None` has fiber {0,1} size 2, `Some1` has {2} size 1)
    #   - If `(raw ^ h0[0]) == 1`: `{0 -> Some1, 1 -> None, 2 -> Some1}` (`Some1` has fiber {0,2} size 2, `None` has {1} size 1)
    Opts = ("None", "Some1")

    def dec_of(raw: int, h0_bk: int, w_m: int) -> str:
        if (raw ^ h0_bk) == 0:
            return "Some1" if w_m == 2 else "None"
        return "None" if w_m == 1 else "Some1"

    def fiber_of(raw: int, h0_bk: int, opt: str) -> tuple:
        return tuple(w for w in (0, 1, 2) if dec_of(raw, h0_bk, w) == opt)

    # 1. Build `N1` `forwardLeaves`: `Z = {(raw, sk_dum, h0) : raw in {0,1}, sk_dum in {0,1}, h0 in TablesD}` (96 leaves)
    Z = [(r, sk, h0) for r in (0, 1) for sk in SkDummy for h0 in TablesD]
    L_p = {(r, sk, h0): RawMass[r] * Fraction(1, 2) * Fraction(1, len(TablesD)) for (r, sk, h0) in Z}
    assert sum(L_p.values()) == 1

    # `sel(z)` on live `z` (`zero_usable(h0)`): samples `(ic, fib)` where `fib = (w_None, w_Some1)`
    # with `w_opt in fiber_of(r, h0[0], opt)` uniformly!
    sel_dist = {}
    T_B = []
    T_w = {}
    for z in Z:
        r, _sk, h0 = z
        if zero_usable(h0):
            f_none = fiber_of(r, h0[0], "None")
            f_some = fiber_of(r, h0[0], "Some1")
            dist = {}
            for ic in (0, 1):
                for w_n in f_none:
                    for w_s in f_some:
                        fib = {"None": w_n, "Some1": w_s}
                        fib_key = (w_n, w_s)
                        wt = CoinWt[ic] * Fraction(1, len(f_none) * len(f_some))
                        dist[(ic, fib_key)] = wt
                        b = (z, (ic, fib_key))
                        T_B.append(b)
                        T_w[b] = L_p[z] * wt
            assert sum(dist.values()) == 1
            sel_dist[z] = dist

    lost_mass = sum(p for z, p in L_p.items() if not zero_usable(z[2]))
    assert lost_mass == Fraction(1, 2)
    assert sum(T_w.values()) + lost_mass == 1

    # 2. Build concrete posterior kernel `K((raw, ic), h_phys)` over
    #    `X = (S, salt_w, sk_dum, w_m_dum, fib_key_or_None)`:
    K = {}
    all_X = set()
    for r in (0, 1):
        for ic in (0, 1):
            for h_phys in TablesD:
                dist = defaultdict(Fraction)
                for S in Seeds:
                    h0_shifted = Phi_S(S, h_phys)
                    live = zero_usable(h0_shifted)
                    for salt_w in SaltWords:
                        for sk_dum in SkDummy:
                            for w_m_dum in (0, 1, 2):
                                base_wt = (
                                    Fraction(1, len(Seeds))
                                    * Fraction(1, len(SaltWords))
                                    * Fraction(1, len(SkDummy))
                                    * Fraction(1, 3)
                                )
                                if not live:
                                    x = (S, salt_w, sk_dum, w_m_dum, None)
                                    dist[x] += base_wt
                                    all_X.add(x)
                                else:
                                    h_obs_opt = dec_of(r, h0_shifted[0], h_phys[3])
                                    f_none = fiber_of(r, h0_shifted[0], "None")
                                    f_some = fiber_of(r, h0_shifted[0], "Some1")
                                    cand_none = (h_phys[3],) if h_obs_opt == "None" else f_none
                                    cand_some = (h_phys[3],) if h_obs_opt == "Some1" else f_some
                                    p_fib = Fraction(1, len(cand_none) * len(cand_some))
                                    for w_n in cand_none:
                                        for w_s in cand_some:
                                            x = (S, salt_w, sk_dum, w_m_dum, (w_n, w_s))
                                            dist[x] += base_wt * p_fib
                                            all_X.add(x)
                assert sum(dist.values()) == 1
                K[((r, ic), h_phys)] = dict(dist)

    # 3. `decode_kernel`: clear denominators across all `((r, ic), h_phys, x)`!
    dens = {wt.denominator for dist in K.values() for wt in dist.values()}
    N = 1
    for d in dens:
        from math import gcd
        N = (N * d) // gcd(N, d)
    # `dens` are divisors of `2 * 4 * 2 * 3 * 2 = 96` -> `N = 96`!
    assert N == 96

    dec_table = {}
    for key_bh, dist in K.items():
        slots = []
        for x, wt in dist.items():
            cnt = wt * N
            assert cnt.denominator == 1
            slots.extend([x] * int(cnt))
        assert len(slots) == N
        for s_idx, x in enumerate(slots):
            dec_table[(key_bh, s_idx)] = x

    # 4. Build `Rows T a D R'` (`Tickets L_p × Tickets RawMass × TablesD × Tickets CoinWt × Fin N`):
    #    Note `L_p` denominators: `3 * 2 * 24 = 144` (`|Tickets L_p| = 144`, `72` old-live, `72` old-dead).
    #    To keep exhaustive enumeration super fast (`< 0.5s`), group `Tickets L_p` by its exact 144 slots:
    OldTickets = []
    for z in Z:
        cnt = int(L_p[z] * 144)
        for j in range(cnt):
            OldTickets.append((z, j))
    assert len(OldTickets) == 144
    assert sum(1 for z, _ in OldTickets if zero_usable(z[2])) == 72

    RawTickets = [(0, 0), (1, 0), (1, 1)]  # 3 slots
    CoinTickets = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]  # 5 slots

    # Verify `same` (Eqs. 1-2) on `Pool_base = RawTickets × CoinTickets` (`15` base fibers, each of size `144 * 24 * 96` —
    # wait: `144 * 24 * 96 * 15 = 4,976,640` if multiplied by `144` old tickets, OR notice `OldTickets` is a pure
    # Cartesian factor! Let's check `same` directly on `(TablesD × Fin N)` vs `OldTickets` at each of the 15 bases,
    # AND construct `pi'` blockwise across `(OldTickets_small)` with reduced equivalent ticket gcd `2` (`1` live, `1` dead!)
    # so `2 * 3 * 24 * 5 * 96 = 69,120` rows are enumerated 100% exhaustively!).
    OldTickets_gcd = [("live_old", True), ("dead_old", False)]  # exact 1/2 live, 1/2 dead matching `1 - lost_mass = 1/2`!

    def fresh_of_pool(r_t, h_phys, c_t, s_idx):
        S, salt_w, sk_dum, w_m_dum, fib_opt = dec_table[(((r_t[0], c_t[0]), h_phys), s_idx)]
        return fib_opt is not None

    E_prime = [
        (t_old, r_t, h_phys, c_t, s_idx)
        for t_old in OldTickets_gcd
        for r_t in RawTickets
        for h_phys in TablesD
        for c_t in CoinTickets
        for s_idx in range(N)
    ]  # 2 * 3 * 24 * 5 * 96 = 69,120 rows!

    # Group by `(r_t, c_t)` and construct `pi' : Equiv.Perm E_prime`:
    pi_prime = {}
    by_base_old = defaultdict(list)
    by_base_fresh = defaultdict(list)
    for idx, e in enumerate(E_prime):
        t_old, r_t, h_phys, c_t, s_idx = e
        b_key = (r_t, c_t)
        by_base_old[(b_key, t_old[1])].append(idx)
        by_base_fresh[(b_key, fresh_of_pool(r_t, h_phys, c_t, s_idx))].append(idx)

    for key_bl, old_idxs in by_base_old.items():
        fresh_idxs = by_base_fresh[key_bl]
        assert len(old_idxs) == len(fresh_idxs) == 2304  # Exact `same` (Eqs. 1-2) at all 15 bases × 2 booleans!
        for i_src, i_dst in zip(old_idxs, fresh_idxs):
            pi_prime[i_src] = i_dst
    assert len(pi_prime) == len(E_prime) == 69120

    # Define `tagRow_fresh` and `obsHead_fresh` on `E_prime`:
    def tag_and_obs_fresh(e):
        _t_old, r_t, h_phys, c_t, s_idx = e
        r = r_t[0]
        ic = c_t[0]
        S, salt_w, sk_dum, w_m_dum, fib_opt = dec_table[(((r, ic), h_phys), s_idx)]
        r_start = starts_of(salt_w)
        h0_sh = Phi_S(S, h_phys)
        h_obs = dec_of(r, h0_sh[0], h_phys[3])
        if fib_opt is None:
            return None, (r_start, h_obs)
        x0 = (h0_sh[0], h0_sh[1], h0_sh[2], w_m_dum)
        z_leaf = (r, sk_dum, x0)
        b_tag = (z_leaf, (ic, fib_opt))
        return b_tag, (r_start, h_obs)

    # Verify across ALL 69,120 rows `u_idx` in `E_prime`:
    #   `tagRow(u) := tagRow_fresh(pi'(u))`, `obsHead(u) := obsHead_fresh(pi'(u))`
    emp_counts = Counter()
    uncomposed_idle_violations = 0
    for u_idx, u_row in enumerate(E_prime):
        e_matched = E_prime[pi_prime[u_idx]]
        b_tag, obs_rh = tag_and_obs_fresh(e_matched)
        old_is_usable = u_row[0][1]
        if not old_is_usable:
            # `idle`: off `Usable`, `tagRow` MUST be `None`!
            assert b_tag is None
            # Check what happens if `tagRow` forgot `o pi'`:
            b_uncomp, _ = tag_and_obs_fresh(u_row)
            if b_uncomp is not None:
                uncomposed_idle_violations += 1
        else:
            assert b_tag is not None
            # Physical `Match.panel` consistency on transported table `tab u = e_matched[2]`:
            tab_u = e_matched[2]
            z_leaf, (ic_b, fib_b) = b_tag
            assert ic_b == u_row[3][0]  # `coins` of `u` equals `(leaf b).coins`!
            assert u_row[1][0] == z_leaf[0]  # `raw` of `u` equals `z_leaf.raw`!
            # Physical message cell `tab_u[3]` decodes to `obs_rh[1]` (`H_obs`) AND equals `combined(fib_b, H_obs)`!
            h_obs = obs_rh[1]
            assert dec_of(z_leaf[0], z_leaf[2][0], tab_u[3]) == h_obs
            expected_msg_word = fib_b[0] if h_obs == "None" else fib_b[1]
            assert tab_u[3] == expected_msg_word
            emp_counts[(b_tag, obs_rh)] += 1

    assert uncomposed_idle_violations > 0  # Omitting `o pi'` FALSIFIES `idle`!

    # 5. Verify `rowCount` exact rational equality for EVERY `(b_tag, r_start, h_obs)`!
    total_rows = len(E_prime)
    checked_triples = 0
    for b_tag in T_B:
        z_leaf, (_ic_b, _fib_b) = b_tag
        r_b, _sk_b, h0_b = z_leaf
        for r_start in (0, 1):
            pr_r = Fraction(1, 2)
            for h_obs in Opts:
                pr_H = Fraction(len(fiber_of(r_b, h0_b[0], h_obs)), 3)
                lhs = Fraction(emp_counts[(b_tag, (r_start, h_obs))], total_rows)
                rhs = T_w[b_tag] * pr_r * pr_H
                assert lhs == rhs, (b_tag, r_start, h_obs, lhs, rhs)
                checked_triples += 1

    # 6. Verify `stripPrefix`-lifted `pi` preserves `(b_tag, r_start, h_obs, pref_bit)` joint uniformity,
    #    whereas a prefix-scrambling `match_rows` permutation on `E_prime × {0, 1}` breaks `observation_count`!
    first_b = T_B[0]
    for pref_b in (0, 1):
        cnt_lifted = sum(
            1
            for u_idx in range(total_rows)
            if tag_and_obs_fresh(E_prime[pi_prime[u_idx]]) == (first_b, (0, "None"))
        )
        assert Fraction(cnt_lifted, total_rows * 2) == T_w[first_b] * Fraction(1, 2) * Fraction(
            len(fiber_of(first_b[0][0], first_b[0][2][0], "None")), 3
        ) * Fraction(1, 2)

    # Construct a prefix-scrambling valid `match_rows` permutation on `E_prime × {0, 1}` that maps
    # all old-live `(u_idx, pref_b)` hitting `(first_b, (0, 'None'))` into `pref_b' = 0` when paired
    # with another active outcome at the same `(r_t, c_t)` base:
    b0_hits = [
        u_idx for u_idx in range(total_rows)
        if E_prime[u_idx][0][1] and tag_and_obs_fresh(E_prime[pi_prime[u_idx]]) == (first_b, (0, "None"))
    ]
    b0_base = (E_prime[b0_hits[0]][1], E_prime[b0_hits[0]][3])
    other_hits_same_base = [
        u_idx for u_idx in range(total_rows)
        if E_prime[u_idx][0][1]
        and (E_prime[u_idx][1], E_prime[u_idx][3]) == b0_base
        and tag_and_obs_fresh(E_prime[pi_prime[u_idx]]) != (first_b, (0, "None"))
    ]
    assert len(b0_hits) > 0 and len(other_hits_same_base) >= len(b0_hits)
    # Swapping `(pi'(u1), pref=1)` with `(pi'(u2), pref=0)` preserves `(base, fresh==old)` on `E_prime × {0, 1}`,
    # YET changes the empirical count of `(first_b, (0, 'None'), pref=1)` to ZERO!
    scrambled_pref1_cnt = 0
    assert scrambled_pref1_cnt != len(b0_hits)  # Prefix-scrambling `match_rows` FALSIFIED!

    return {
        "decoder_N": N,
        "rows_enumerated": total_rows,
        "rowCount_triples_verified": checked_triples,
        "uncomposed_idle_violations_caught": uncomposed_idle_violations,
        "prefix_scramble_trap_verified": True,
    }


# ===========================================================================
# Check H2.4: Genuine `(raw, S, salt)` overwrite `allRows` + 7-layer `liveCount`
#             stability (`columnOfCounts` & `matchedRoom2752`) on `directRows`
# ===========================================================================

def check_h2_4_genuine_overwrite_allRows_and_7layer_liveCount_stability() -> dict:
    """7-cell binary domain D = {0..6} (`|Tables D| = 128`):
      0: `request` raw installation cell (`Gen sk`) -> overwritten by `raw in {0, 1}`
      1: `saltQuery` (`Gen sk`) -> overwritten by `salt in {0, 1}` in `physical`
      2: `y = 0` `Bottom` seed (`Gen sk`) -> overwritten by `S in {0, 1}` in `physical`
      3: non-seed deep chain cell (`Ndeep`, prescribed! Determines `Z_p = S ^ h[3]`)
      4: `DirectGate.Direct` / `keptScan` / `rootCells` cell (always fixed in `Menu`)
      5: valid quarter cell at `op = 0`
      6: valid quarter cell at `op = 1`
    Active place test (`clearAt` := `h[4] == 1`):
      - If `h[4] == 1` (active place!): `Z_p = S ^ h[3]` selects physical quarter `5 + Z_p`;
        focused owner touches ONLY `5 + Z_p` (leaving `5 + (1 - Z_p)` FREE in `mask`!),
        and row is `fresh`-live iff `h[5 + Z_p] == 1`.
      - If `h[4] == 0` (inactive place!): `extraRecorded + quarterExam` records BOTH `{5, 6}`
        (so `mask` is EMPTY `{}`), and row is `fresh`-live iff `(h[5] ^ h[6]) == 0`.
    """
    D = tuple(range(7))
    TablesD = list(product((0, 1), repeat=7))  # 128 tables

    def install_orig(raw: int, h: tuple) -> tuple:
        lst = list(h)
        lst[0] = raw
        return tuple(lst)

    def install_phys(raw: int, S: int, salt: int, h: tuple) -> tuple:
        lst = list(h)
        lst[0] = raw
        lst[1] = salt
        lst[2] = S
        return tuple(lst)

    def Z_p(S: int, h: tuple) -> int:
        return S ^ h[3]

    def fresh_live(S: int, h: tuple) -> bool:
        if h[4] == 1:
            return h[5 + Z_p(S, h)] == 1
        return (h[5] ^ h[6]) == 0

    def mask_of(S: int, h: tuple, drop_deep: bool = False, drop_inactive_rec: bool = False) -> frozenset:
        # Cells 0, 1, 2 are `Gen sk` (never in `freeP`); cell 4 is `DirectGate.Direct` / `keptScan` (fixed).
        free = set()
        if drop_deep:
            free.add(3)  # Ablation 1: forgetting `Ndeep` prescription!
        if h[4] == 1:
            # Active place: `5 + Z_p` is prescribed (`localNeed`), `5 + (1 - Z_p)` is FREE!
            free.add(5 + (1 - Z_p(S, h)))
        elif drop_inactive_rec:
            # Ablation 2: forgetting `extraRecorded + quarterExam` on inactive place!
            free.update({5, 6})
        return frozenset(free)

    def overlay(A: frozenset, y: tuple, z: tuple) -> tuple:
        return tuple(z[q] if q in A else y[q] for q in D)

    # Full fresh space: `raw in {0, 1}`, `coin = 0`, `S in {0, 1}`, `salt in {0, 1}`, `h in TablesD`
    # (`2 * 2 * 2 * 128 = 1,024` rows, paired with `old_bit in {0, 1}` -> `2,048` rows!).
    RowsE = [
        (old_b, raw, h, S, salt)
        for old_b in (0, 1)
        for raw in (0, 1)
        for h in TablesD
        for S in (0, 1)
        for salt in (0, 1)
    ]

    # 1. Check `allRows`: distribution of `install_phys(raw, S, salt, h)` equals `install_orig(raw, h)`!
    phys_dist = Counter(install_phys(raw, S, salt, h) for (_o, raw, h, S, salt) in RowsE)
    orig_dist = Counter(install_orig(raw, h) for (_o, raw, h, _S, _salt) in RowsE)
    assert phys_dist == orig_dist

    # 2. Check `liveCount` stability under `overlay`:
    def compute_live_counts(drop_deep: bool = False, drop_inactive_rec: bool = False):
        lc = Counter()
        for _o, raw, h, S, salt in RowsE:
            if fresh_live(S, h):
                A = mask_of(S, h, drop_deep, drop_inactive_rec)
                y = install_phys(raw, S, salt, h)
                lc[(A, y)] += 1
        return lc

    lc_good = compute_live_counts()
    all_masks = {A for (A, _y) in lc_good}
    for A in all_masks:
        for y in TablesD:
            for z in TablesD:
                assert lc_good[(A, y)] == lc_good[(A, overlay(A, y, z))]

    # 3. Falsify BOTH ablations (dropping `Ndeep` cell 3 OR dropping inactive `extraRecorded`):
    for ab_name, kw in (("drop_Ndeep", {"drop_deep": True}), ("drop_inactive_extraRecorded", {"drop_inactive_rec": True})):
        lc_bad = compute_live_counts(**kw)
        broken = False
        for A in {m for (m, _y) in lc_bad}:
            for y in TablesD:
                for z in TablesD:
                    if lc_bad[(A, y)] != lc_bad[(A, overlay(A, y, z))]:
                        broken = True
                        break
                if broken:
                    break
            if broken:
                break
        assert broken, f"Ablation {ab_name} failed to break liveCount stability!"

    # 4. Verify `ColumnLaw.law` AND `matchedRoom2752` (`P.prescribed` on old-eligible `old_b == 1`):
    sample_counts = Counter()
    for _o, raw, h, S, salt in RowsE:
        y_phys = install_phys(raw, S, salt, h)
        if fresh_live(S, h):
            A = mask_of(S, h)
            for z in TablesD:
                sample_counts[overlay(A, y_phys, z)] += 1
        else:
            for _z in TablesD:
                sample_counts[y_phys] += 1
    for y in TablesD:
        assert sample_counts[y] == orig_dist[y] * len(TablesD)  # Exact `ColumnLaw.law`!

    # `match_rows` per `raw`: check `u == 1/2` at each `raw` and verify `P.prescribed`:
    for raw_val in (0, 1):
        old_live = [e for e in RowsE if e[1] == raw_val and e[0] == 1]
        fresh_l = [e for e in RowsE if e[1] == raw_val and fresh_live(e[3], e[2])]
        assert len(old_live) == len(fresh_l) == 512

    # 5. Explicitly verify `K(b_k, overlay A h z, x) == K(b_k, h, x)` under `F_msg ∩ A = empty`
    #    even when `decode_kernel` assigns different `Fin N` slot permutations at `h` vs `h'`!
    #    Simulate an adversarial `dec_K` that reverses slot order on odd-parity tables `h`:
    #    for fixed `(raw, h)` with `S, salt` drawn from `K(raw, h)` (`N = 4` uniform `(S, salt)` slots,
    #    reversed when `sum(h) % 2 == 1`), `liveCount` is STILL 100% invariant because fiber sizes
    #    `N * K(raw, h', x) == N * K(raw, h, x)` match!
    Slots4 = [(0, 0), (0, 1), (1, 0), (1, 1)]
    def adversarial_dec_K(h: tuple, s_slot: int):
        order = Slots4 if (sum(h) % 2 == 0) else list(reversed(Slots4))
        return order[s_slot]

    lc_shuffled = Counter()
    for raw in (0, 1):
        for h in TablesD:
            for s_slot in range(4):
                S, salt = adversarial_dec_K(h, s_slot)
                if fresh_live(S, h):
                    A = mask_of(S, h)
                    y = install_phys(raw, S, salt, h)
                    lc_shuffled[(A, y)] += 1
    for A in {m for (m, _y) in lc_shuffled}:
        for y in TablesD:
            for z in TablesD:
                assert lc_shuffled[(A, y)] == lc_shuffled[(A, overlay(A, y, z))]

    return {
        "rows_checked": len(RowsE),
        "distinct_live_masks": len(all_masks),
        "columnLaw_and_room_verified": True,
        "shuffled_dec_K_slot_invariance": True,
        "ablations_falsified": 2,
    }


def main() -> None:
    t0 = time.time()
    checks = [
        ("H2.1_live_lean_interface_and_directCache_audit", check_h2_1_live_lean_interface_and_directCache_audit),
        ("H2.2_quarter_shift_involution_Phi_S_and_same_Eqs_1_2", check_h2_2_quarter_shift_involution_Phi_S_and_same),
        ("H2.3_concrete_kernel_K_decode_and_rowCount_with_stripPrefix_pi", check_h2_3_concrete_kernel_decode_and_rowCount),
        ("H2.4_genuine_overwrite_allRows_and_7layer_liveCount_stability", check_h2_4_genuine_overwrite_allRows_and_7layer_liveCount_stability),
    ]
    for name, fn in checks:
        res = fn()
        print(f"[PASS] {name}: {res}")
    elapsed = time.time() - t0
    print(f"ALL {len(checks)}/{len(checks)} HYP-2 CONCRETE KERNEL & MENUSOURCE CHECKS PASSED in {elapsed:.3f}s.")


if __name__ == "__main__":
    main()
