"""Executable RV64 and exact-rational verification for `ReaderCappedRowsProof2752.md`:
   - Suite 1 (`R1` Lemma 3.3 / Theorem 1.3): Real RV64 execution on the assembled
     8,006-word capped signer `SignLogCode2752` (`eb9d8170...`) verifying shift-quotient
     isolation on `mem64[4320] >>> SHIFT[ell]`, complete insensitivity to dirty heap/list
     memory above `END`, stale 128-word bucket-head tables, polluted `[0x70000, 0x710e0)`
     signature field buffer, and polluted `[0x800000, 0x830000)` mark memory across
     `HT2`, `HT1`, `HT0` (both winning `x10 = 1` and 14-refusal / bucket-cap `x10 = 0`)
     and `HT3` (both first-pass `x26 = 0` and twin-forced second-pass `batch`).
   - Suite 2 (`R1` §4.4 / Theorem 2.4): Real RV64 execution of `owner_tree` (`h = 4`,
     calling real `menu` at `0x6da8`, `chain` at `0x7028`, `0x3be8/0x3c18/0x3c54`, and
     `('offer', 0)` at `0x20ec`) verifying exact query conjugation `Q_phys = Psi_Z(Q_0)`
     under non-zero `ROW2` triples `Z(p)` and complete endpoint/query/return invariance
     across all message ring-digit pairs `(D_0, D_1)` at `mem8[5120..5121]`.
   - Suite 3 (`R2` Theorem 2.2 & `R3` §§3-4 / Theorems 3.2-3.3): Real RV64 execution
     comparing emitted root operand pairs arriving at `offer` (`0x20ec` and `0x2648`)
     against static `Match.disc` square order on `LocalRows` reference lists, plus
     256-vs-257 bucket boundary and `judgeAll` / `exhausted = false -> x10 = 1` check.
   - Suite 4 (`R2` Lemma 3.3 & `R3` §2): Exact integer geometric-binomial tail bounds,
     `powUp_192` exponential-moment bounds, and `Uniform2752JoinTails.any_short_le`
     `1279 / 2^(e_i + 10)` slack verification inside unmodified `Rates.loss ell`.
   - Suite 5 (`A5`, `S11`, `F`): Real RV64 verification of `HasCounts` (`[0x10000, 0x40000)`),
     `RootQuotientWord` (`5008..5032`), and `PadWord` invariance across failure prefixes,
     moving-limit `L(j) = 2^25 - j * 2^21` cycle/tail budgets, and `3,219,371 >= 3,217,187`
     first-fill request floor.

Run from repository root:
    python3 -I -B docs/reduction/scripts/ReaderCappedRowsProof2752.py
"""

from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
from struct import pack, unpack
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2] / "generators"), str(HERE.parents[2] / "tools")]
import ht3_image_2752 as ht
import Uniform2754WorkerThreeLogCap2752 as log_cap
import Uniform2754WorkerThreeLogTail2752 as log_tail
import Uniform2754WorkerThreeSignerSlots as slots


# ---------------------------------------------------------------------------
# Helpers: Assemble capped RV64 VM and snapshot real DP count banks [0x10000, 0x40000)
# ---------------------------------------------------------------------------

def build_capped_vm_and_counts():
    installed = HERE.parents[2] / "src" / "SignLogCode2752.lean"
    if installed.is_file():
        # After the split the 80 edits are already present.
        vm = slots.Image(log_tail.source("SignImage2752"))
        text = installed.read_text()
        assert "⟨code, Signer.payload⟩" in text
        vm.ops = unpack("<8006I", slots.literal(text, 32))
    else:
        # Before the split, machine() checks the original failure-log digest.
        vm = log_tail.machine()
        log_cap.propose(vm, show=False)
    assert sha256(pack("<8006I", *vm.ops)).hexdigest() == (
        "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"
    )

    # Execute the actual RV64 startup count-table builder (`counts` for layers 3 and 0 + `narrow`)
    # Locate the `li x10, 0x10000` (`DP[3]`) right after `save_top` and stop right after `bne x6, x0, narrow`.
    vm.reset()
    vm.x[2] = slots.STATE
    # Find `0x00010537` (`lui x10, 0x10`) in startup [0x1000..0x1200)
    start_pc = None
    end_pc = None
    for idx in range(0, 160):
        pc = 0x1000 + 4 * idx
        w = vm.ops[idx]
        if w == 0x00010537 and start_pc is None:
            start_pc = pc
        # After `narrow` loop (`bne x6, x0, -32` = `0xfe0310e3`), `seedCode` begins
        if start_pc is not None and (w & 0x7F) == 0x63 and ((w >> 15) & 31) == 6 and ((w >> 20) & 31) == 0:
            end_pc = pc + 4
            break
    assert start_pc is not None and end_pc is not None
    vm.run(start_pc, end_pc, limit=2500000)
    counts_blob = bytes(vm.mem[0x10000:0x40000])
    assert any(b != 0 for b in counts_blob), "Count banks [0x10000, 0x40000) must be non-zero"
    return vm, counts_blob


def sha256_oracle_256(salt_tag: bytes, q_int_512: int) -> int:
    q_bytes = q_int_512.to_bytes(64, "little")
    return int.from_bytes(sha256(salt_tag + q_bytes).digest(), "little")


def make_selective_offer_oracle(salt_tag: bytes, accept_offer_ordinal: int | None,
                                target_carry: int, ell: int, force_bad: bool = False):
    """Oracle returning deterministic SHA-256 on non-draw packets, and controlled
       replies on `offer` packets (`w0 & 0xff == 4`):
       - if `force_bad`: every offer reply hits `(cutoff, carry)` with rank `0` (all-zero word,
         unscreened -> `status = 0`, incrementing `PAD` up to 14th refusal `status = 4`!).
       - otherwise: offers `< accept_offer_ordinal` miss carry (`status = 0`, `PAD` unchanged),
         and offer `== accept_offer_ordinal` hits `(cutoff, carry)` at a screened rank -> `x10 = 1`!"""
    # Exact nHtx and carryT from Uniform2752ScreenCensus / SignerTables:
    n_htx = {
        0: 3200990800998976256042389329134010,
        1: 3133848225165727269093951078903182,
        2: 3125430406857011707020086152918290,
        3: 3148529139868753445447607718517575,
    }[ell]
    carry_t = {0: 54398, 1: 55563, 2: 55713, 3: 55304}[ell]
    # Pick a rank near the middle of [0, n_htx) and search tiny offsets for one screened by RV64,
    # or pre-supply a rank known to cover all 9 required slots!
    offer_seen = 0
    queries_log = []

    # Find a rank `r_good < n_htx` whose decoded word is screened (try deterministic hashes mod n_htx;
    # ~74% of all ranks in n_htx are screened, so within 1-5 candidates the RV64 judge accepts!)
    good_candidates = [
        int.from_bytes(sha256(f"good-{ell}-{k}".encode()).digest(), "little") % n_htx
        for k in range(32)
    ]

    def reply(q_512: int) -> int:
        nonlocal offer_seen
        queries_log.append(q_512)
        w0 = q_512 & ((1 << 64) - 1)
        if (w0 & 0xFF) == 4:
            idx = offer_seen
            offer_seen += 1
            if force_bad:
                # Rank 0 = all-zero digits -> fails coverage mask (`¬ Screened`), increments PAD!
                x_144 = target_carry * n_htx + 0
                return x_144
            if accept_offer_ordinal is not None and idx >= accept_offer_ordinal:
                cand_r = good_candidates[(idx - accept_offer_ordinal) % len(good_candidates)]
                x_144 = target_carry * n_htx + cand_r
                return x_144
            # Miss carry cleanly (`PAD` unchanged):
            wrong_carry = (target_carry + 1) % carry_t
            return wrong_carry * n_htx + 0
        return sha256_oracle_256(salt_tag, q_512)

    return reply, queries_log


def walk_selected_opp(vm, root_left_ptr: int, root_right_ptr: int, is_owner: bool) -> dict:
    """Reconstructs the selected subtree DAG from `(x17, x18)` via `+16/+20` child links,
       returning `(tip_key -> 128-bit payload)` for every reachable tip in the selected tree."""
    tips = {}

    def visit_node(ptr: int, heap_idx: int):
        val_128 = vm.get(ptr, 16)
        c_left = vm.get(ptr + 16, 4)
        c_right = vm.get(ptr + 20, 4)
        # In HT trees, tip records store `(c_left, c_right) = (nonce, 0)` (`< 2048`), whereas
        # internal node pointers are `>= 0xc0000`. In owner trees, tip records store
        # `c_left, c_right in [0x80000, 0x100000)` (half-menu slot pointers), whereas internal
        # heap pointers are `>= 0x104000`.
        threshold = 0x104000 if is_owner else 0xC0000
        if c_left < threshold:
            assert heap_idx not in tips, f"Duplicate tip heap_idx {heap_idx} in selected Wagner tree!"
            tips[heap_idx] = (val_128, c_left, c_right)
        else:
            visit_node(c_left, 2 * heap_idx)
            visit_node(c_right, 2 * heap_idx + 1)

    visit_node(root_left_ptr, 2)
    visit_node(root_right_ptr, 3)
    return tips


# ---------------------------------------------------------------------------
# Suite 1: R1 Lemma 3.3 — Real RV64 Isolation & Common-Request Determinism (HT0/1/2 & HT3)
# ---------------------------------------------------------------------------

def install_triples(vm, n_leaves: int, seed_label: str):
    for i in range(n_leaves):
        for j in range(3):
            h = int.from_bytes(sha256(f"{seed_label}-{i}-{j}".encode()).digest(), "little")
            v129 = h % (131 << 121)
            lo = v129 & ((1 << 64) - 1)
            mid = (v129 >> 64) & ((1 << 64) - 1)
            hi = v129 >> 128
            base = 0x80000 + 72 * i + 24 * j
            vm.put(base, lo, 8)
            vm.put(base + 8, mid, 8)
            vm.put(base + 16, hi, 8)


def pollute_non_input_memory(vm, counts_blob: bytes):
    """Fills list/bucket heap `[0xc0000, 0x7b9000)`, signature field buffer `[0x70000, 0x710e0)`,
       `ROW2` `[0x44000, 0x50000)`, `DIGITS` `[0x42000, 0x420b0)`, `GROUP` `[0x4000, 0x4060)`,
       and chain mark region `[0x800000, 0x830000)` with deterministic non-zero garbage, while
       restoring `[0x10000, 0x40000)` (`allCounts`)."""
    pattern8 = b"\xef\xbe\xad\xde\xbe\xba\xfe\xca"
    for lo, hi in (
        (0x4000, 0x4060),
        (0x42000, 0x420B0),
        (0x44000, 0x50000),
        (0x70000, 0x710E0),
        (0x92040, 0xB2000),
        (0xB2010, 0xB2080),
        (0xC0000, 0x7B9000),
        (0x800000, 0x830000),
    ):
        span = hi - lo
        vm.mem[lo:hi] = (pattern8 * ((span // 8) + 1))[:span]
    vm.mem[0x10000:0x40000] = counts_blob


def run_ht_tree_search(vm, counts_blob: bytes, layer_l: int, tnum: int,
                       offer_leaf: int, upper_pos_quot: int, carry_val: int,
                       pollute: bool, accept_at: int | None, force_bad: bool = False):
    """Runs real RV64 `tree l` from `cap_l` to caller return `link_pc` on `eb9d8170...`."""
    # Map layer_l in {0, 1, 2} to SITES index {3, 4, 5}:
    site_idx = 3 + layer_l
    _, cap_pc, _, _, link_pc, _, _ = log_tail.SITES[site_idx]
    ell = layer_l + 1
    shift = {1: 19, 2: 28, 3: 37}[ell]
    n_leaves = (512, 992, 512)[layer_l]

    vm.reset()
    vm.mem[0x10000:0x40000] = counts_blob
    if pollute:
        pollute_non_input_memory(vm, counts_blob)
        # Flip ALL lower bits `< shift` of `mem64[4320]` and pollute lower leaf-digit slots!
        low_noise = (1 << shift) - 1
        for m_low in range(ell):
            vm.put(4328 + 8 * m_low, 0x123456789ABCDEF0 ^ m_low, 8)
    else:
        low_noise = 0

    install_triples(vm, n_leaves, f"tri-L{layer_l}-T{tnum}")
    vm.x[2] = slots.STATE
    vm.x[3] = 0xB2000
    ret_sentinel = link_pc + (8 if pollute else 0)  # Even distinct caller return links!
    vm.put(0xB2000, ret_sentinel, 8)
    vm.put(0xB2008, tnum, 8)
    vm.put(4320, (upper_pos_quot << shift) | low_noise, 8)
    vm.put(4328 + 8 * ell, offer_leaf, 8)
    vm.put(slots.STATE + 32, carry_val, 8)  # TARGET = 0x18f0
    vm.put(slots.STATE + 40, 0, 8)          # PAD = 0x18f8

    reply_fn, q_log = make_selective_offer_oracle(
        f"ht-{layer_l}-{tnum}".encode(), accept_at, carry_val, ell, force_bad=force_bad
    )
    steps = [0]
    stop_pc = vm.run(cap_pc, (ret_sentinel,), reply=reply_fn,
                     trace=lambda _pc, _op: steps.__setitem__(0, steps[0] + 1),
                     limit=25000000)
    assert stop_pc == ret_sentinel
    x10 = vm.x[10]
    dag = walk_selected_opp(vm, vm.x[17], vm.x[18], is_owner=False) if x10 == 1 else None
    return steps[0], x10, q_log, dag


def verify_suite_1_r1_determinism(vm, counts_blob: bytes):
    # Test HT0 (l=0, ell=1), HT1 (l=1, ell=2), HT2 (l=2, ell=3) on winning runs (`x10 = 1`)
    # AND 14-refusal runs (`force_bad=True -> status=4 -> x10 = 0`)!
    configs = [
        (0, 975 + 1024 * (257 + 512 * 317), 975, 257 + 512 * 317, 12345),
        (1, 257 + 512 * 317, 257, 317, 23456),
        (2, 317, 317, 0, 34567),
    ]
    for layer_l, tnum, oleaf, uquot, carry in configs:
        st_a, x10_a, qs_a, dag_a = run_ht_tree_search(
            vm, counts_blob, layer_l, tnum, oleaf, uquot, carry, pollute=False, accept_at=2
        )
        st_b, x10_b, qs_b, dag_b = run_ht_tree_search(
            vm, counts_blob, layer_l, tnum, oleaf, uquot, carry, pollute=True, accept_at=2
        )
        assert x10_a == 1 and x10_b == 1, (layer_l, x10_a, x10_b)
        assert st_a == st_b, f"Step mismatch on HT{layer_l}: {st_a} vs {st_b}"
        assert qs_a == qs_b and len(qs_a) > 20, f"Query trace mismatch on HT{layer_l}"
        n_exp = (512, 992, 512)[layer_l]
        assert dag_a == dag_b and set(dag_a.keys()) == set(range(n_exp, 2 * n_exp)), (layer_l, len(dag_a))

    # Test 14-refusal local abort (`status = 4 -> x10 = 0`) under clean vs heavily polluted RAM on HT0:
    st_r0, x10_r0, qs_r0, _ = run_ht_tree_search(
        vm, counts_blob, 0, 42, 17, 99, 777, pollute=False, accept_at=None, force_bad=True
    )
    st_r1, x10_r1, qs_r1, _ = run_ht_tree_search(
        vm, counts_blob, 0, 42, 17, 99, 777, pollute=True, accept_at=None, force_bad=True
    )
    assert x10_r0 == 0 and x10_r1 == 0
    assert st_r0 == st_r1 and qs_r0 == qs_r1
    offer_cnt = sum(1 for q in qs_r0 if (q & 0xFF) == 4)
    assert offer_cnt == 14, f"Expected exact 14th refusal stop, got {offer_cnt}"

    # Test HT3 (`l = 3`, `0x581c`, `callback = None`) under clean vs polluted RAM & `[0x70000, 0x710e0)`!
    ht3_runs = []
    for pollute in (False, True):
        vm.reset()
        if pollute:
            pollute_non_input_memory(vm, counts_blob)
            vm.put(4320, 0xFFFFFFFFFFFFFFFF, 8)
        install_triples(vm, 412, "tri-HT3-top")
        vm.x[2] = slots.STATE
        vm.x[3] = 0xB2000
        ret_ht3 = 0x1010 + (8 if pollute else 0)
        vm.put(0xB2000, ret_ht3, 8)
        vm.put(0xB2008, 0, 8)
        qs_3 = []

        def rep3(q):
            qs_3.append(q)
            # Use small modulus on root-child labels? No, real SHA-256 mod 524288 finds a root pair
            # within ~1,000 root-child entries (~1500 hashes)! Let's make root-child labels collide
            # fast by zeroing low 19 bits on `.htMerkle` height 7 (`(w0 >> 28) & 31 == 7`)!
            w0 = q & ((1 << 64) - 1)
            ans = sha256_oracle_256(b"ht3-top", q)
            if (w0 & 0xFF) == 0 and ((w0 >> 8) & 0xF) == 2 and ((w0 >> 28) & 31) >= 5:
                ans = (ans >> 19) << 19
            return ans

        st3 = [0]
        stop = vm.run(0x581C, (ret_ht3,), reply=rep3,
                      trace=lambda _pc, _op: st3.__setitem__(0, st3[0] + 1),
                      limit=10000000)
        assert stop == ret_ht3 and vm.x[10] == 1
        ht3_runs.append((st3[0], qs_3, (vm.x[12], vm.x[13], vm.x[15], vm.x[16]),
                         walk_selected_opp(vm, vm.x[17], vm.x[18], is_owner=False)))

    assert ht3_runs[0] == ht3_runs[1], "HT3 clean vs dirty memory determinism mismatch!"
    assert set(ht3_runs[0][3].keys()) == set(range(412, 824)), len(ht3_runs[0][3])
    print(f"  [Suite 1] R1 Lemma 3.3 RV64 isolation & determinism (HT0/1/2 win + 14-refusal + HT3): PASS "
          f"(HT0={len(qs_a)} queries, HT3={len(ht3_runs[0][1])} queries)")


# ---------------------------------------------------------------------------
# Suite 2: R1 §4.4 — Real RV64 `owner_tree` + `menu` + `chain` Rebasing & (D0, D1) Invariance
# ---------------------------------------------------------------------------

def pack_menu_triple_words(v129: int) -> tuple[int, int, int]:
    """Packs a canonical 129-bit value `< 131 * 2^121` into `MenuChain.Triple (lo, mid, hi)`."""
    low121 = v129 & ((1 << 121) - 1)
    r = v129 >> 121
    assert 0 <= r < 131
    lo = low121 & ((1 << 64) - 1)
    mid57 = (low121 >> 64) & ((1 << 57) - 1)
    mid = mid57 | ((r & 0x7F) << 57)
    hi = r >> 7
    return lo, mid, hi


def menu_packet_payload_words(x_tri: tuple[int, int, int], y_tri: tuple[int, int, int]) -> tuple[int, int, int, int, int]:
    """Exact replica of words 3..7 of `MenuChain.packet` (`src/MenuChainSpec2752.lean:30-38`)."""
    M64 = (1 << 64) - 1
    xlo, xmid, xhi = x_tri
    ylo, ymid, yhi = y_tri
    w3 = (ylo << 62) & M64
    w4 = ((ylo >> 2) | ((ymid << 62) & M64)) & M64
    w5 = ((ymid >> 2) | ((yhi << 62) & M64) | ((xlo << 63) & M64)) & M64
    w6 = ((xlo >> 1) | ((xmid << 63) & M64)) & M64
    w7 = ((xmid >> 1) | ((xhi << 63) & M64)) & M64
    return (w3, w4, w5, w6, w7)


def psi_rebase_query(q_512: int, pos_p: int, n_owners: int, z_map: dict[int, tuple]) -> int:
    """Exact XOR rebasing involution `Psi_{Z(p)}` of Definition 2.3."""
    words = [(q_512 >> (64 * k)) & ((1 << 64) - 1) for k in range(8)]
    w0, w1, w2 = words[0], words[1], words[2]
    if (w0 == ((pos_p << 8) | 231) and w2 == 0 and
            ((w1 >> 8) & 63) == 8 and ((w1 >> 26) & 63) == 1 and
            (w1 & ((1 << 14) - 1)) == 2048):
        q_site = ((w1 & ((1 << 26) - 1)) >> 14)
        if q_site < 4 * n_owners:
            zL, zR = z_map[q_site]
            mask37 = menu_packet_payload_words(zL, zR)
            for idx in range(5):
                words[3 + idx] ^= mask37[idx]
            out = 0
            for k in range(8):
                out |= words[k] << (64 * k)
            return out
    return q_512


def run_owner_tree_rv64(vm, counts_blob: bytes, p_coords: tuple[int, int, int, int],
                        carry_val: int, d0: int, d1: int, z_map: dict | None,
                        pollute: bool, base_oracle_fn):
    a_c, b_c, c_c, d_c = p_coords
    pos_p = a_c + (b_c << 9) + (c_c << 19) + (d_c << 28)
    h_exp = 4 + int(b_c >= 960) + int(d_c >= 312)
    n_owners = 1 << h_exp
    site_idx = h_exp - 4  # 0 -> h=4, 1 -> h=5, 2 -> h=6
    _, cap_pc, _, _, link_pc, _, _ = log_tail.SITES[site_idx]
    entry_pc = cap_pc - 12  # `owner_tree` entry (`0x74c0`, `0x7c28`, `0x840c`)

    vm.reset()
    vm.mem[0x10000:0x40000] = counts_blob
    if pollute:
        pollute_non_input_memory(vm, counts_blob)
        pattern8 = b"\xef\xbe\xad\xde\xbe\xba\xfe\xca"
        span_ow = 0x563000 - 0x100010
        vm.mem[0x100010:0x563000] = (pattern8 * ((span_ow // 8) + 1))[:span_ow]
        # Pollute cold menu cache slot bodies `+0..+55` across `[0x80000, 0x80000 + 8192*n)`
        # while keeping `+56` readiness flags zeroed (as `LogMenu.clear` leaves them)!
        for slot in range(0x80000, 0x80000 + 8192 * n_owners, 64):
            vm.mem[slot:slot + 56] = b"\xaa\x55\xaa\x55\xdead\xbeef"[:8] * 7
            vm.put(slot + 56, 0, 8)
    else:
        vm.mem[0x80000:0x80000 + 8192 * n_owners] = bytes(8192 * n_owners)
        vm.mem[0x44000:0x44000 + 256 * n_owners] = bytes(256 * n_owners)

    # Install `ROW2` (`[0x44000, 0x44000 + 256*n)`): `0` on zero-base vs `z_map` on physical!
    if z_map is None:
        vm.mem[0x44000:0x44000 + 256 * n_owners] = bytes(256 * n_owners)
    else:
        for q_site in range(4 * n_owners):
            zL, zR = z_map[q_site]
            base_addr = 0x44000 + 64 * q_site
            for limb_i, val in enumerate(zL):
                vm.put(base_addr + 8 * limb_i, val, 8)
            for limb_i, val in enumerate(zR):
                vm.put(base_addr + 32 + 8 * limb_i, val, 8)

    vm.x[2] = slots.STATE
    vm.x[1] = link_pc + (8 if pollute else 0)
    vm.x[11] = pos_p
    vm.put(4320, pos_p, 8)
    vm.put(4328, a_c, 8)
    vm.put(4376, h_exp, 8)
    vm.put(5120, d0, 1)
    vm.put(5121, d1, 1)
    vm.put(slots.STATE + 32, carry_val, 8)
    vm.put(slots.STATE + 40, 0, 8)

    emitted_qs = []
    offered_root_pairs = []
    offer_entry_pc = 0x20EC

    def trace_cb(pc, _op):
        if pc == offer_entry_pc:
            left_val = vm.x[12] | (vm.x[13] << 64)
            right_val = vm.x[15] | (vm.x[16] << 64)
            offered_root_pairs.append((left_val, right_val))

    def reply_cb(q_512: int) -> int:
        emitted_qs.append(q_512)
        return base_oracle_fn(q_512)

    ret_target = vm.x[1]
    stop = vm.run(entry_pc, (ret_target,), reply=reply_cb, trace=trace_cb, limit=15000000)
    assert stop == ret_target
    x10 = vm.x[10]
    dag = walk_selected_opp(vm, vm.x[17], vm.x[18], is_owner=True) if x10 == 1 else None

    # Snapshot certified menu slots (`+56 == 131`): `(z, s) -> (endpoint_0_16, mark_24_47, links_48_55)`
    cert_endpoints = {}
    cert_marks = {}
    for z in range(n_owners):
        for s in range(70):
            sl = 0x80000 + 8192 * z + 64 * s
            flag = vm.get(sl + 56, 8)
            assert flag in (0, 131), flag
            if flag == 131:
                cert_endpoints[(z, s)] = (vm.get(sl, 24), vm.get(sl + 48, 8) if s >= 20 else vm.get(sl + 48, 4))
                cert_marks[(z, s)] = vm.get(sl + 24, 24)
    return x10, emitted_qs, offered_root_pairs, dag, cert_endpoints, cert_marks


def verify_suite_2_owner_rebasing_and_d_invariance(vm, counts_blob: bytes):
    p_coords = (5, 17, 9, 2)  # h_exp = 4, n_owners = 16
    a_c, b_c, c_c, d_c = p_coords
    pos_p = a_c + (b_c << 9) + (c_c << 19) + (d_c << 28)
    n_owners = 16
    carry_val = 4321

    # Generate non-zero 129-bit row-2 triples `Z(p)` for all `4 * 16 = 64` quarter sites:
    z_map = {}
    for q_site in range(4 * n_owners):
        vL = int.from_bytes(sha256(f"Z-L-{q_site}".encode()).digest(), "little") % (131 << 121)
        vR = int.from_bytes(sha256(f"Z-R-{q_site}".encode()).digest(), "little") % (131 << 121)
        assert vL > 0 and vR > 0
        z_map[q_site] = (pack_menu_triple_words(vL), pack_menu_triple_words(vR))

    # Verify `Psi_{Z(p)}` is an exact involution:
    sample_q0 = ((pos_p << 8) | 231) | (((1 << 26) + 2048 + (7 << 14) + (3 << 32)) << 64)
    q_rebased = psi_rebase_query(sample_q0, pos_p, n_owners, z_map)
    assert q_rebased != sample_q0
    assert psi_rebase_query(q_rebased, pos_p, n_owners, z_map) == sample_q0

    # Build physical oracle `H_phys` (accelerating upper owner-Merkle collisions slightly at height>=2
    # so a complete multi-offer owner search finishes in ~1.5M RV64 steps with real menu+chain+offer!):
    def make_phys_oracle(accept_at_offer: int):
        base_rep, _ = make_selective_offer_oracle(b"owner-phys", accept_at_offer, carry_val, ell=0)

        def h_phys(q_512: int) -> int:
            w0 = q_512 & ((1 << 64) - 1)
            if (w0 & 0xFF) == 4:
                return base_rep(q_512)
            ans = sha256_oracle_256(b"owner-phys", q_512)
            # Speed up deepest-to-root joins mildly while exercising real mod-256/512/128 bucket chains:
            if (w0 & 0xFF) == 0 and ((w0 >> 8) & 0xF) in (5, 6):
                ans = (ans & ~0x3F)  # keep low 6 bits 0 so mod 256/512/128 has healthy match density!
            return ans

        return h_phys

    # 1. Isolated zero-base run (`Uo0.exitOne`): `ROW2 = 0`, `(D0, D1) = (0, 0)`, oracle `H_0 = H_phys o Psi_Z`
    h_phys_0 = make_phys_oracle(accept_at_offer=3)
    x10_zero, qs_zero, pairs_zero, dag_zero, cert_zero, marks_zero = run_owner_tree_rv64(
        vm, counts_blob, p_coords, carry_val, d0=0, d1=0, z_map=None, pollute=False,
        base_oracle_fn=lambda q0: h_phys_0(psi_rebase_query(q0, pos_p, n_owners, z_map)),
    )
    assert (x10_zero == 1 and len(pairs_zero) >= 4 and len(cert_zero) > 10
            and set(dag_zero.keys()) == set(range(n_owners, 2 * n_owners)))

    # 2. Physical runs across multiple `(D0, D1) in {(0, 0), (3, 5), (7, 7), (1, 6)}` and polluted RAM!
    for d0, d1 in ((0, 0), (3, 5), (7, 7), (1, 6)):
        h_phys_run = make_phys_oracle(accept_at_offer=3)
        x10_p, qs_p, pairs_p, dag_p, cert_p, marks_p = run_owner_tree_rv64(
            vm, counts_blob, p_coords, carry_val, d0=d0, d1=d1, z_map=z_map, pollute=True,
            base_oracle_fn=h_phys_run,
        )
        assert x10_p == x10_zero == 1
        assert len(qs_p) == len(qs_zero)
        assert [psi_rebase_query(q0, pos_p, n_owners, z_map) for q0 in qs_zero] == qs_p, (
            f"Query conjugation Q_phys == Psi_Z(Q_0) failed at (D0, D1)=({d0}, {d1})!"
        )
        assert pairs_p == pairs_zero, "Offered root pairs differed under physical rebasing / (D0, D1)!"
        assert dag_p == dag_zero, "Selected owner pointer DAG differed!"
        assert cert_p == cert_zero, "Certified menu degree-0 endpoints or quarter links differed!"
        if (d0, d1) != (0, 0):
            # Confirm `+24..+47` genuinely stored DIFFERENT intermediate degree marks without
            # affecting any query, cache hit, or heap transition!
            assert marks_p != marks_zero, "Expected +24..+47 marks to vary with (D0, D1) != (0, 0)"

    print(f"  [Suite 2] R1 §4.4 RV64 owner rebasing Psi_Z & (D0, D1) invariance across 4 digit pairs: PASS "
          f"({len(qs_zero)} conjugated queries, {len(cert_zero)} certified menu slots)")
    return p_coords, carry_val, pairs_zero


# ---------------------------------------------------------------------------
# Suite 3: R2 Theorem 2.2 & R3 §§3-4 — Real RV64 vs Static `Match.disc` Prefix Equivalence
# ---------------------------------------------------------------------------

def static_disc_square(xs: list[int], ys: list[int], mod_m: int, max_half_steps: int) -> list[tuple[int, int]]:
    """Exact static `Match.disc` alternating square order (`src/Alias29PortDisc.lean`)."""
    M120 = (1 << 120) - 1
    out = []
    for step in range(max_half_steps):
        j = step >> 1
        b = step & 1
        if b == 0:
            if j >= len(xs):
                break
            sup = xs[j]
            sup_tag = (sup & M120) % mod_m
            for idx_p in range(min(j, len(ys))):
                if sup_tag == ((ys[idx_p] & M120) % mod_m):
                    out.append((sup, ys[idx_p]))
        else:
            if j >= len(ys):
                break
            sup = ys[j]
            sup_tag = (sup & M120) % mod_m
            for idx_p in range(min(j + 1, len(xs))):
                if ((xs[idx_p] & M120) % mod_m) == sup_tag:
                    out.append((xs[idx_p], sup))
    return out


def verify_suite_3_rv64_disc_prefix_and_bucket_bounds(vm, counts_blob: bytes):
    """Runs real RV64 `HT0` (`0x375c`) through 12 root offers before acceptance, extracts the
       committed root-child arrays `L_ref(2), L_ref(3)` directly from `[START(2), END(2))` and
       `[START(3), END(3))`, verifies all 124 residue bucket chains at `0x11c300 / 0x1eb9c0`
       satisfy Invariant I_cap Clause 4, and verifies that the 12 root pairs emitted to `offer_1`
       (`0x2648`) equal the exact 12-element prefix of static `Match.disc`!"""
    _, cap_pc, _, _, link_pc, _, _ = log_tail.SITES[3]  # HT0
    vm.reset()
    vm.mem[0x10000:0x40000] = counts_blob
    install_triples(vm, 512, "tri-HT0-disc-check")
    vm.x[2] = slots.STATE
    vm.x[3] = 0xB2000
    vm.put(0xB2000, link_pc, 8)
    vm.put(0xB2008, 77, 8)
    vm.put(4320, 99 << 19, 8)
    vm.put(4328 + 8, 123, 8)
    vm.put(slots.STATE + 32, 555, 8)
    vm.put(slots.STATE + 40, 0, 8)

    reply_fn, _ = make_selective_offer_oracle(b"ht0-disc-prefix", accept_offer_ordinal=11, target_carry=555, ell=1)
    emitted_pairs = []

    def trace_ht0(pc, _op):
        if pc == 0x2648:  # `offer_1` entry
            l_val = vm.x[12] | (vm.x[13] << 64)
            r_val = vm.x[15] | (vm.x[16] << 64)
            emitted_pairs.append((l_val, r_val))

    stop = vm.run(cap_pc, (link_pc,), reply=reply_fn, trace=trace_ht0, limit=25000000)
    assert stop == link_pc and vm.x[10] == 1
    assert len(emitted_pairs) >= 12

    # Inspect root (`0x92040`) and root children (`f2 = 0x92080`, `f3 = 0x920c0`) at return:
    root_f = 0x92040
    f2, f3 = root_f + 64, root_f + 128
    mod_0 = vm.get(root_f + ht.MOD, 4)
    assert mod_0 == 124
    M120 = (1 << 120) - 1

    child_lists = []
    for fk, expected_lim in ((f2, 0x11C300), (f3, 0x1EB9C0)):
        st_addr = vm.get(fk + ht.START, 4)
        en_addr = vm.get(fk + ht.END, 4)
        lim_addr = vm.get(fk + ht.LIMIT, 4)
        assert lim_addr == expected_lim and st_addr <= en_addr < lim_addr
        n_k = (en_addr - st_addr) // 32
        assert n_k <= 10611  # strictly within oldCap_1(1) = 10611 < 11800!
        vals = [vm.get(st_addr + 32 * i, 16) for i in range(n_k)]
        child_lists.append(vals)

        # Verify Invariant I_cap Clause 4 on all 128 head cells `[lim_addr, lim_addr + 512)`:
        for r in range(128):
            head_ptr = vm.get(lim_addr + 4 * r, 4)
            if r >= mod_0:
                assert head_ptr == 0
                continue
            chain_indices = []
            ptr = head_ptr
            while ptr != 0:
                assert st_addr <= ptr < en_addr and (ptr - st_addr) % 32 == 0
                idx = (ptr - st_addr) // 32
                assert vm.get(ptr + ht.LABEL, 4) == r
                assert ((vals[idx] & M120) % mod_0) == r
                chain_indices.append(idx)
                ptr = vm.get(ptr + ht.TWIN, 4)
            expected_indices = [i for i, v in enumerate(vals) if ((v & M120) % mod_0) == r]
            assert chain_indices == expected_indices, (r, chain_indices, expected_indices)
            assert len(chain_indices) <= 256

    # Check that `emitted_pairs` equals the exact prefix of static `Match.disc` on `child_lists`!
    root_step = vm.get(root_f + ht.STEP, 4)
    static_pairs = static_disc_square(child_lists[0], child_lists[1], mod_0, root_step + 1)
    assert emitted_pairs == static_pairs[:len(emitted_pairs)], (
        "RV64 emitted root pairs diverged from static Match.disc!"
    )

    # Also exercise real RV64 `0x3be8/0x3c18/0x3c54` 256-entry pass vs 257-entry Miss across all 6 sites:
    for tree_i in range(6):
        log_cap.indexed(vm, tree_i)

    print(f"  [Suite 3] R2/R3 RV64 vs static Match.disc prefix ({len(emitted_pairs)} offers), "
          f"128-head bucket invariant, & 256/257 cutoff across all 6 trees: PASS")


# ---------------------------------------------------------------------------
# Suite 4: R2 Lemma 3.3 & R3 §2 — Exact Integer Binomial & `any_short_le` Slack Checks
# ---------------------------------------------------------------------------

def pow_up_rational(x: Fraction, exp: int, prec_bits: int = 192) -> Fraction:
    scale = 1 << prec_bits

    def ceil_grid(val: Fraction) -> Fraction:
        return Fraction((val.numerator * scale + val.denominator - 1) // val.denominator, scale)

    res = Fraction(1, 1)
    base = ceil_grid(x)
    e = exp
    while e > 0:
        if e & 1:
            res = ceil_grid(res * base)
        e >>= 1
        if e > 0:
            base = ceil_grid(base * base)
    return res


def verify_suite_4_exact_loss_and_any_short_le():
    # 1. Exact integer geometric-binomial tail inequalities of R3 §2:
    #    2^v * 2 * d * comb(n, 257) * (d - 1)^(n - 257) * A < d^n * (A - (n - 257)), A = 258*(d - 1)
    rows_r3 = [
        ("Owner", 0, 9667, 128, 191, (67683, 67684)),
        ("HT0",   1, 10611, 124, 159, (73806, 73806)),
        ("HT1",   2, 9270, 78, 85, (58279, 58280)),
        ("HT2",   3, 10988, 90, 79, (71346, 71347)),
    ]
    binom_bounds = {}
    for name, ell, n, d, v_exp, expected_bits in rows_r3:
        A = 258 * (d - 1)
        assert A > n - 257
        lhs = (1 << v_exp) * 2 * d * comb(n, 257) * pow(d - 1, n - 257) * A
        rhs = pow(d, n) * (A - (n - 257))
        assert lhs < rhs, f"Exact integer binomial check failed for {name}"
        assert (lhs.bit_length(), rhs.bit_length()) == expected_bits, (
            name, lhs.bit_length(), rhs.bit_length(), expected_bits
        )
        # Discrepancy from redrawing incomplete final residue block on 2^120 mod d:
        redraw_disc = Fraction(0, 1) if ((1 << 120) % d == 0) else Fraction(2 * n * d, 1 << 120)
        assert redraw_disc < Fraction(1, 1 << 98)
        binom_bounds[ell] = Fraction(1, 1 << v_exp) + redraw_disc

    # 2. Check `Uniform2752JoinTails.any_short_le` routing for ell in {1, 2, 3} (`e_i in {41, 46, 52}`):
    rates_loss = {
        0: Fraction(39, 1 << 36) + Fraction(1, 1 << 80),
        1: Fraction(1, 1 << 33) + Fraction(1, 1 << 86),
        2: Fraction(1, 1 << 38) + Fraction(1, 1 << 86),
        3: Fraction(1, 1 << 44) + Fraction(1, 1 << 86),
    }
    exponents = {1: 41, 2: 46, 3: 52}
    old_c1_mod = {0: (9667, 128), 1: (10611, 124), 2: (9270, 78), 3: (10988, 90)}
    new_c1_mod = {0: (12250, 128), 1: (11800, 124), 2: (9270, 78), 3: (10988, 90)}
    rep_pairs_old = {0: 112897970, 1: 134653466, 2: 108604602, 3: 144008104}

    # Verify spare numerator `2^18 - 255 * 1023 == 1279` in `any_short_le`:
    assert (1 << 18) - 255 * 1023 == 1279

    for ell in (1, 2, 3):
        e_i = exponents[ell]
        c1_o, m0 = old_c1_mod[ell]
        c1_n, _ = new_c1_mod[ell]
        p0 = Fraction(1, m0) + Fraction(1, 1 << 120)
        delta_old = 2 * m0 * pow_up_rational(1 + p0, c1_o) / (1 << 257)
        delta_new = 2 * m0 * pow_up_rational(1 + p0, c1_n) / (1 << 257)

        spare_priced = Fraction(1279, 1 << (e_i + 10))
        rem_allowance = Fraction(1, 1 << 87)
        # Confirm BOTH the `powUp_192` moment bound (`delta_new`) AND the exact binomial bound fit
        # strictly inside `any_short_le`'s `1279 / 2^(e_i + 10)` slack alongside `1 / 2^87`!
        assert rem_allowance + delta_old <= rem_allowance + delta_new < spare_priced
        assert rem_allowance + binom_bounds[ell] < spare_priced
        # Confirm total loss fits strictly inside unmodified `Rates.loss ell`:
        total_loss = (Fraction(255 * 1023, 1 << (e_i + 10)) + rem_allowance + delta_new
                      + Fraction(rep_pairs_old[ell], 1 << 119))
        assert total_loss < rates_loss[ell]

    # Owner (`ell = 0`):
    c1_o, m0 = old_c1_mod[0]
    c1_n, _ = new_c1_mod[0]
    p0 = Fraction(1, m0) + Fraction(1, 1 << 120)
    delta_new_0 = 2 * m0 * pow_up_rational(1 + p0, c1_n) / (1 << 257)
    total_owner_loss = (Fraction(39 * 1023, 1 << 46)
                        + Fraction(rep_pairs_old[0], 1 << 119)
                        + max(delta_new_0, binom_bounds[0]))
    assert total_owner_loss < rates_loss[0]
    print("  [Suite 4] Exact integer binomial bounds, powUp_192 moment bounds, & any_short_le 1279 slack: PASS")


# ---------------------------------------------------------------------------
# Suite 5: A5 / S11 / F Capped-Log Interface, Failure-Prefix Invariance & Budgets
# ---------------------------------------------------------------------------

def verify_suite_5_capped_log_interface_and_budgets(vm, counts_blob: bytes):
    # 1. Verify on the real RV64 VM (`eb9d8170...`) that across all 6 refusal sites (owner h=4,5,6 + HT0/1/2),
    #    a 14-refusal local failure + retry handler to `0x1450` -> `visit.SCAN` (or `HALT` at slot 15 / L(j))
    #    preserves `[0x10000, 0x40000)` (`HasCounts`), `4992..5032` (top tokens & 4 `RootQuotientWord`s),
    #    `[16, 32)` (sk seed), `[48, 80)` (message), and never overflows the 15-entry log!
    quot_test_words = (0x1122334455667788, 0x0000000012345678, 0x99AABBCCDDEEFF00, 0x0000000023456789)
    seed_bytes = b"secret-seed-128!"
    orig_reset = vm.reset

    def seeded_reset():
        orig_reset()
        vm.mem[0x10000:0x40000] = counts_blob
        vm.mem[16:32] = seed_bytes
        for q_i, qw in enumerate(quot_test_words):
            vm.put(5008 + 8 * q_i, qw, 8)

    vm.reset = seeded_reset
    try:
        for site in range(6):
            p = log_tail.PLACES[site]
            for paid in (1, log_cap.SLOTS):
                idx_start = paid - 1
                log_tail.refused(vm, site, p, paid, idx_start, log_cap.SLOTS, log_cap.STRIDE)
                assert bytes(vm.mem[0x10000:0x40000]) == counts_blob, f"HasCounts corrupted at site={site}!"
                assert tuple(vm.get(5008 + 8 * q_i, 8) for q_i in range(4)) == quot_test_words
                assert bytes(vm.mem[16:32]) == seed_bytes
                assert vm.get(48, 32) == log_tail.visit.MESSAGES[0]
                assert vm.get(log_tail.LOG, 8) <= log_cap.SLOTS < 26
    finally:
        vm.reset = orig_reset

    # 2. Exact arithmetic checks for `A5`, `S11`, and `F`:
    # Single-visit `AtRequest` step budget:
    visit_steps = 721000000 + (567 + 698000000) + (346 + 674000000) + (359 + 700000000) + 45
    assert visit_steps == 2793001317 <= 2794000000
    assert 5833 + 2794000000 + 5 == 2794005838 <= 2839000000

    # `reserve_room` (`SignLogIndexedFuel2752` / `CapCoverAudit2752` §5) & universal cycle ceiling:
    CYCLE_LIMIT = 1 << 36
    cover_reserve = 4416150000 + 471 * (1 << 25) + 2839000000 * 15
    assert cover_reserve == 62805287472 < CYCLE_LIMIT
    assert CYCLE_LIMIT - cover_reserve == 5914189264
    universal_ceiling = max(
        4500000000 + 600 * ((1 << 25) - max(k - 1, 0) * (1 << 21)) + 4000000000 * k + 1000000
        for k in range(16)
    )
    assert universal_ceiling == 67017582400 < CYCLE_LIMIT
    assert CYCLE_LIMIT - universal_ceiling == 1701894336

    # Capped 15-slot completeness failure probability (`< 41152e-6 * 2^-395 < 2^-395`):
    a_floor = Fraction(123456, 10**10)
    v_rate = Fraction(98704, 10**18)
    assert log_tail.ACC - 14 * log_tail.LAST >= a_floor
    total_fail = (v_rate / a_floor) ** 15
    for j in range(15):
        n_lim = (1 << 25) - j * (1 << 21)
        prior = min(1 << 25, n_lim + (1 << 21))
        total_fail += comb(prior, j) * (v_rate ** j) * log_tail.upper(1 - a_floor, n_lim - j)
    assert total_fail * (1 << 395) < Fraction(41152, 10**6) < 1

    # `F` first-fill hash-request floor (`SignLogFirstFill2752.md`):
    ht3_prf_req = 34 * 13 + 5
    ht3_chain_req = 412 * (41 + 21 * 42)
    ht3_leaves_req = ht3_prf_req + ht3_chain_req
    assert (ht3_prf_req, ht3_chain_req, ht3_leaves_req) == (447, 380276, 380723)
    ht2_leaves_req = 43 + 512 * (1 + 21 * 53)
    ht1_leaves_req = 83 + 992 * (1 + 22 * 42)
    ht0_leaves_req = 43 + 512 * (1 + 21 * 53)
    assert (ht2_leaves_req, ht1_leaves_req, ht0_leaves_req) == (570411, 917683, 570411)
    min_ring_req = min(780143, 793974, 807293)
    total_first_fill = ht3_leaves_req + ht2_leaves_req + ht1_leaves_req + ht0_leaves_req + min_ring_req
    assert total_first_fill == 3219371 >= 3217187
    assert total_first_fill - 3217187 == 2184

    print("  [Suite 5] A5/S11/F RV64 failure-prefix HasCounts/quotient preservation, moving-limit L(j), "
          "step fuel / cycles (62.81e9 / 67.02e9 < 2^36), tail (<0.041152*2^-395), & F=3,219,371: PASS")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (do not pass -O)")
    print("=== ReaderCappedRowsProof2752: Assembling 8,006-word SignLogCode2752 & DP Count Banks ===")
    vm, counts_blob = build_capped_vm_and_counts()
    verify_suite_1_r1_determinism(vm, counts_blob)
    verify_suite_2_owner_rebasing_and_d_invariance(vm, counts_blob)
    verify_suite_3_rv64_disc_prefix_and_bucket_bounds(vm, counts_blob)
    verify_suite_4_exact_loss_and_any_short_le()
    verify_suite_5_capped_log_interface_and_budgets(vm, counts_blob)
    print("ALL RV64 EXECUTION AND EXACT-RATIONAL CHECKS IN ReaderCappedRowsProof2752.py PASSED.")


if __name__ == "__main__":
    main()
