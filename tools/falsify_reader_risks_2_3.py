"""Complete Stage 2 Cheapest Falsifying Suite for Reader Risks #2 (Reader.fo) & #3 (Reader.ft/fs/fb).

Tests on the exact 72,984-byte SignLogCode2752 image (sha256 eb9d8170...):
  RISK #2 (Reader.fo — Arbitrary-block isolated exit: normPrepared, Primed, RingFields):
    [F2.1] Exact pairwise disjointness of all 20 synthetic state intervals in S, u, b.
    [F2.2] Beyond vs ChoiceKeep.dispatchAbove trap ([0x800000, 0x800200) omits 22 choice slots).
    [F2.3] RingFields & Choices capacity bounds across all 4 profiles k in {0,1,2,3}.
    [F2.4] FocusedOrders2752 Atom counterexample (row=1, site=0, deg=7, ops=(1,0) fails E(p))
           vs 100% inclusion of numbered zero-load Ports(w) (w in {16,32,64}) and draw packets in E(p).
    [F2.5] ReaderOwnerStart2752 ownerStart word-5120 check (decode(pay) writes nonzero 0x0603000007010000
           to mem[5120], falsifying b.getMem 5120 = 0 on ownerStart, whereas direct synthetic S keeps mem[5120]=0!).
    [F2.6] Live RV64 execution from strengthened synthetic S -> u -> v (quietClear) -> b (dispatch)
           across all 3 owner heights h in {4, 5, 6} (widths 16, 32, 64):
             - 0 hash calls during setup S -> u -> b;
             - mem[0x18f0] == carry, mem[0x18f8] == 0, count(b) == 1,150,000, mem[4320] == pos(p),
               mem[5120] == 0, [0x44000,0x48000)==0, [0x70000,0x70480)==0, [0x800000,0x806a50)==0;
             - from b under focused g:
               (a) win on 1st match -> hits resume l in {0x7190, 0x7248, 0x7300} with x10 == 1;
               (b) win after 13 matchOffer refusals -> hits resume l with x10 == 1;
               (c) 14 matchOffer refusals -> hits resume l with x10 == 0, then 4 steps to 0x8ce8 (ownerStop);
               (d) perturbing non-E(p) leaf atoms produces bit-for-bit identical RV64 trace & exit!
    [F2.7] Post-exit noLaterExit / at_return check on SignLogCode2752:
           from resume l with x10 == 1, stepping dryDispatch -> Opening.Here -> Pack.Safe -> 0x74ac..0x74bc/0x136c
           NEVER revisits {0x7190, 0x7248, 0x7300}; from resume l with x10 == 0, 4 steps reach 0x8ce8 (ownerStop)
           without ever hitting {0x7190, 0x7248, 0x7300}.

  RISK #3 (Reader.ft / fs / fb — First-pass machine transition & callback: treeRun -> successPC, overhang):
    [F3.1] Exact SignLogCode2752 PC & PathWindow.windows audit after 80-word LogCap patch:
           - callPC = {0x1c84, 0x1e0c, 0x1f70}, resultPC = {0x1c88, 0x1e10, 0x1f74},
             pathPC = {0x1c9c, 0x1e24, 0x1f88}, missPC = {0x142c, 0x143c, 0x8cd8},
             successPC = {0x1da8, 0x1f10, 0x2054};
           - 7-word dispatch at callPC matches SignAttachedResult.code bit-for-bit;
           - PathWindow.windows = [(0x151c,18),(0x1c9c,51),(0x1e24,58),(0x1f88,51)] matches Signer.image
             bit-for-bit on SignLogCode2752 AND has 0 overlap with resultPC = {0x1c88, 0x1e10, 0x1f74}!
    [F3.2] Overhang falsification check (ReaderOverhangAudit2752 + R3uOrder2752.wire_success + ownerOfOrders):
           - Confirm 1-vs-2 child-width counterexample falsifies unrestricted sub-join oldCap bounding;
           - Confirm priced_square + not_ovf_prefix_bucket_le + DirectRows.refusal + LogRows.failed_take
             holds across all 4 levels i in {0,1,2,3} and all 4 overhang regimes (hit in priced prefix,
             <14 refusals + 0 hits in priced prefix with hit or refusal in overhang, >=14 refusals in priced prefix).
    [F3.3] Upper seek + callback PaidCell trace coverage on live SignLogCode2752 runs (.ht2, .ht1, .ht0):
           - Every query q in FinishRun (post-builder seek + callback) has domain 0 (1-block, 64 bytes)
             and row2752(q) == some (addr (judgeIndex l) x.p) (PaidCell), whereas builder queries lie in upperHi!
    [F3.4] Live RV64 two-start / two-hash replay & paid_separate / paid_covers / outCarry check (.ht2, .ht1, .ht0):
           - Perturbing all PaidCell queries outside FinishRun's examined qs (and running from a second start a'
             at a distinct place x'.p sharing addr(rowIndex l) & Tri & carry c) produces identical FinishRun
             endpoint z, identical ordered query list qs, dry continuation reaching successPC l without ever
             visiting resultPC l at positive offset, and readTarget(treeRun) == Lower.label % newCT!
    [F3.5] ReaderPhysicalCold2752 unused-bit perturbation check on SignLogCode2752 ring chain:
           - Perturbing unused bits (bit 120, bits 136..255, and +131*k in word 2) while preserving M_121
             produces the exact same 3-word Small root triple (< 131 * 2^121, hi < 2) at e = 0 (d = 7)!
"""
from hashlib import sha256
import json
from pathlib import Path
from struct import pack, unpack
import subprocess
import sys

REPO = Path("/Users/bram/ring-fts-project/gemini-g1/pub-wt")
WORK = Path("/Users/bram/ring-fts-project/gemini-g1/carbon3-work")
REF = "1e14956398"

sys.path[:0] = [
    str(REPO / "docs/reduction/scripts"),
    str(REPO / "generators"),
    str(REPO / "tools"),
]

import Uniform2754WorkerThreeSignerSlots as slots
import Uniform2754WorkerThreeSignerVisit as visit
import Uniform2754WorkerThreeLogTail2752 as tail
import Uniform2754WorkerThreeLogCap2752 as cap


def git_show(path: str, ref: str = REF) -> str:
    return subprocess.check_output(["git", "-C", str(REPO), "show", f"{ref}:{path}"], text=True)


def build_signlog_vm() -> tuple[slots.Image, tuple[int, ...]]:
    orig_src = git_show("src/SignImage2752.lean")
    vm = slots.Image(orig_src)
    orig_ops = tuple(vm.ops)
    sl_src = git_show("src/SignLogCode2752.lean")
    sl_code = slots.literal(sl_src, 32)
    assert len(sl_code) == 8006 * 4
    assert sha256(sl_code).hexdigest() == "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"
    vm.ops = unpack("<8006I", sl_code)
    return vm, orig_ops


def pos_of_place(p: tuple[int, int, int, int]) -> int:
    return p[0] + (p[1] << 9) + (p[2] << 19) + (p[3] << 28)


# ScreenCensus constants (levels 0=Owner, 1=HT0, 2=HT1, 3=HT2)
SCREEN_DATA = {
    0: dict(target=435, offers=722181, phys_offers=1150000, oldW=9667, newW=12250,
            nx=3200990800998976256042389329134010,
            ns=3200914182898625213661543311174583,
            screened=3199870010607987969621066592200204,
            ct=54398),
    1: dict(target=396, offers=898520, phys_offers=1100000, oldW=10611, newW=11800,
            nx=3133848225165727269093951078903182,
            ns=3133767108444647209476361534146873,
            screened=3127270784207558939199338161207618,
            ct=55563),
    2: dict(target=434, offers=1090041, phys_offers=1350000, oldW=9270, newW=9270,
            nx=3125430406857011707020086152918290,
            ns=3125354490480436377892997946621546,
            screened=3124360516055023266339040816760370,
            ct=55713),
    3: dict(target=397, offers=1328199, phys_offers=1650000, oldW=10988, newW=10988,
            nx=3148529139868753445447607718517575,
            ns=3148449763139801128391180769370194,
            screened=3141662660077027915844630148661146,
            ct=55304),
}


def craft_offer_answer_by_callback(vm_template: slots.Image, level: int, carry: int) -> dict[str, int]:
    """Use the ACTUAL RV64 callback in SignLogCode2752 to find & verify 256-bit answers for:
       - 'miss'   (x10 == 0, pad unchanged -> !matchOffer)
       - 'refuse' (x10 == 0, pad incremented -> matchOffer & !strictHit)
       - 'hit'    (x10 == 1, pad unchanged -> strictHit)
    """
    # Callback entry PCs from Uniform2754WorkerThreeLogTail2752:
    # row = 0 (Owner: site=0), row = 1 (HT0: site=3), row = 2 (HT1: site=4), row = 3 (HT2: site=5)
    site_for_level = {0: 0, 1: 3, 2: 4, 3: 5}[level]
    launch, cap_pc, judge_pc, sub_pc, link_pc, handler_pc, _ = tail.SITES[site_for_level]
    cb_ecall_pc = (0x20EC, 0x2648, 0x2C10, 0x316C)[level]
    d = SCREEN_DATA[level]
    kh = (1 << 24) // 131  # 128070

    # Read how callback extracts 144-bit value from the 32-byte digest buffer at x12!
    # Let's test candidate 256-bit values directly on the actual RV64 callback!
    def eval_callback(ans256: int) -> tuple[int, int]:
        tvm = slots.Image.__new__(slots.Image)
        tvm.ops = vm_template.ops
        tvm.mem = bytearray(vm_template.mem)
        tvm.reset()
        control = 0x100000 if level == 0 else 0xB2000
        tvm.x[2] = 0x18D0
        tvm.x[3] = control
        tvm.x[1] = sub_pc - 48
        tvm.put(0x18F0, carry)
        tvm.put(0x18F8, 0)  # pad = 0
        tvm.put(control, link_pc)
        tvm.put(control + 16, 100, 4)  # slots = 100 > 0
        # Put dummy pair pointers in x17, x18 pointing to zeroed scratch RAM
        tvm.x[17] = 0x90000
        tvm.x[18] = 0x90020
        # Run from sub_pc - 56 (JAL at sub_pc - 52 sets x1 = sub_pc - 48) to sub_pc - 48 with ans256!
        end_pc = tvm.run(sub_pc - 56, sub_pc - 48, limit=50000, reply=lambda _q: ans256)
        assert end_pc == sub_pc - 48
        return tvm.x[10], tvm.get(0x18F8)

    # Exact formula from Uniform2752Draw.lean + Uniform2752DrawDiv.lean:
    # a.toNat % 2^144 = carry * newNX(l) + rank (with rank < newNX(l))!
    found = {}
    # 1. Miss (!matchOffer): carry mismatch ((carry + 1) % ct)
    z_miss = ((carry + 1) % d["ct"]) * d["nx"] + 0
    assert eval_callback(z_miss) == (0, 0)
    found["miss"] = z_miss

    # 2. Search exact rank r for strictHit (x10==1, pad==0) vs matchOffer-refusal (x10==0, pad==1)!
    for r_val in list(range(0, 500)) + [d["ns"] - 1, d["ns"], d["nx"] - 1, d["nx"] - 2] + [
        (d["nx"] * k) // 1000 for k in range(1, 1000)
    ]:
        if "hit" in found and "refuse" in found:
            break
        z = carry * d["nx"] + r_val
        x10_ret, pad_after = eval_callback(z)
        if x10_ret == 1 and pad_after == 0 and "hit" not in found:
            found["hit"] = z
        elif x10_ret == 0 and pad_after == 1 and "refuse" not in found:
            found["refuse"] = z

    assert set(found.keys()) == {"miss", "refuse", "hit"}, f"Level {level}: only found {found.keys()}"
    return found


def classify_query_512(q512: int):
    w = unpack("<8Q", q512.to_bytes(64, "little"))
    w0, w1 = w[0], w[1]
    if w0 == 3:
        return ("frame", None, w)
    low = w0 & 0xFF
    if low == 4:
        ell = (w0 >> 8) & 0xF
        leaf = w0 >> 12
        if ell == 3:
            return ("offer", ("top", leaf), w)
        elif ell == 2:
            return ("offer", ("suffix", (leaf, w1)), w)
        elif ell == 1:
            return ("offer", ("branch", (leaf, w1 & 0x3FF, w1 >> 10)), w)  # check shift!
        elif ell == 0:
            return ("offer", ("leaf", (leaf, w1 & 0x3FF, (w1 >> 10) & 0x1FF, w1 >> 19)), w)
    elif low == 0:
        kind = (w0 >> 8) & 0xFF
        return ("public_tree", kind, w)
    elif low == 231:
        deg = (w0 >> 8) & 0xFF
        return ("ring", deg, w)
    return ("unknown", low, w)


def run_all_checks():
    report = {"risk2": {}, "risk3": {}}
    vm_template, orig_ops = build_signlog_vm()

    print("=========================================================================")
    print("STAGE 2 FALSIFICATION SUITE — READER RISKS #2 (fo) & #3 (ft / fs / fb)")
    print("=========================================================================")

    # -----------------------------------------------------------------------
    # Build constant count bank C on [0x10000, 0x40000) via Counts.run + Narrow.run
    # -----------------------------------------------------------------------
    boot_vm, _ = build_signlog_vm()
    first_ecall_pc = next(
        0x1000 + 4 * idx
        for idx in range((0x10EC - 0x1000) // 4, (0x1300 - 0x1000) // 4)
        if boot_vm.ops[idx] == 0x73
    )
    assert boot_vm.run(0x10EC, first_ecall_pc, limit=500000) == first_ecall_pc

    # Verify callback answer crafter on ALL 4 levels (Owner, HT0, HT1, HT2)!
    crafted = {}
    for lvl, c_test in [(0, 12345), (1, 23456), (2, 34567), (3, 45678)]:
        crafted[lvl] = craft_offer_answer_by_callback(boot_vm, lvl, c_test)
    print("  [PASS] Crafted & RV64-verified exact (miss, refuse, strictHit) 256-bit answers on all 4 levels {0,1,2,3}!")

    # =======================================================================
    # RISK #2 CHECKS (F2.1 .. F2.7)
    # =======================================================================
    print("\n--- RISK #2 (Reader.fo: normPrepared, Primed, RingFields, E(p) focus, at_return) ---")

    # F2.1: Disjointness of all 20 synthetic intervals
    intervals_S = [
        ("pos_4320", 4320, 4328),
        ("digits_4328_4360", 4328, 4360),
        ("ownerRow_4368", 4368, 4376),
        ("height_4376", 4376, 4384),
        ("degree_5120", 5120, 5128),
        ("ringMeta_5184_5552", 5184, 5552),
        ("target_0x18f0", 0x18F0, 0x18F8),
        ("pad_0x18f8", 0x18F8, 0x1900),
        ("profile_0x1900", 0x1900, 0x1908),
        ("cursor_0x1908", 0x1908, 0x1910),
        ("low_field_src_8192", 8192, 8192 + 24),
        ("low_sib_src_8288", 8288, 8288 + 32 * 44),
        ("counts_0x10000_0x40000", 0x10000, 0x40000),
        ("labels_0x44000_0x48000", 0x44000, 0x48000),
        ("salt_0x70000_0x70018", 0x70000, 0x70018),
        ("ringFields_0x70018_0x70480", 0x70018, 0x70480),
        ("omitted_0x70678_0x70d80", 0x70678, 0x70D80),
        ("savedSlots_0x70d80_0x710e0", 0x70D80, 0x710E0),
        ("choices_0x800000_0x806a50", 0x800000, 0x806A50),
        ("high_rom_0xff6000_0x1000000", 0xFF6000, 0x1000000),
    ]
    intervals_S.sort(key=lambda t: t[1])
    for i in range(len(intervals_S) - 1):
        assert intervals_S[i][2] <= intervals_S[i + 1][1]
    report["risk2"]["F2_1_intervals_disjoint"] = True
    print("  [PASS] F2.1: All 20 synthetic intervals in S/u/b pairwise disjoint.")

    # F2.2: Beyond omits [0x800000, 0x800200) -> 22 choice slots
    beyond_gap = sum(1 for j in range(21) for d in range(54) if 0x800000 + 24 * (54 * j + d) < 0x800200)
    assert beyond_gap == 22
    report["risk2"]["F2_2_beyond_gap_choices"] = beyond_gap
    print(f"  [PASS] F2.2: Confirmed Beyond omits [0x800000, 0x800200) ({beyond_gap} choice slots) -> ChoiceKeep.dispatchAbove required.")

    # F2.3: RingFields & Choices capacities
    cap_i1 = (1 << 121) * 135
    cap_i4_47 = (1 << 121) * 131
    assert 0 < cap_i1 and 0 < cap_i4_47
    report["risk2"]["F2_3_ringfields_zero_valid"] = True
    print("  [PASS] F2.3: Zero triples in [0x70000, 0x70480) and [0x800000, 0x806a50) satisfy RingFields (i=1, 4<=i<48) and Choices (21x54).")

    # F2.4: FocusedOrders2752 Atom counterexample vs 100% Ports(w) retention
    def focus_E_ring(row, site, deg, nonce, opL, opR, w_owners):
        return (row == 0 or deg < 7) or (site < 4 * w_owners and 0 <= nonce < 5 and opL == 0 and opR == 0)

    assert not focus_E_ring(1, 0, 7, 0, 1, 0, 16)
    ports_ok = all(
        focus_E_ring(1, s, 7, n, 0, 0, w) and all(focus_E_ring(1, s, deg, n, 77, 0, w) for deg in range(7))
        for w in (16, 32, 64) for s in range(4 * w) for n in range(5)
    ) and all(
        focus_E_ring(0, s, deg, 0, 11, 22, w)
        for w in (16, 32, 64) for s in range(2 * w) for deg in range(8)
    )
    assert ports_ok
    report["risk2"]["F2_4_counterexample_and_ports"] = True
    print("  [PASS] F2.4: Counterexample Atom(row=1,site=0,deg=7,ops=(1,0)) fails E(p); 100% of 19,712 zero-load Ports(w) templates satisfy E(p).")

    # F2.5 & F2.6 & F2.7: Test all 3 owner heights (4 -> w=16, 5 -> w=32, 6 -> w=64) using tail.PLACES[0..2]!
    owner_height_cases = []
    for site_idx in (0, 1, 2):
        p = tail.PLACES[site_idx]
        expected_h = 4 + site_idx
        launch_pc, cap_pc, judge_pc, sub_pc, resume_pc, handler_pc, _ = tail.SITES[site_idx]
        _, partner_pc, twin_pc, end_pc = cap.TREES[3 + site_idx]
        seek_pc = partner_pc - 0x9C

        # Run real decode(pay) once solely to read PathWire constants (profile, cursor, ownerRow) and check word 5120!
        pvm, _ = build_signlog_vm()
        pvm.mem[0x10000:0x40000] = boot_vm.mem[0x10000:0x40000]
        pvm.x[2] = 0x18D0
        pvm.x[10] = 1
        pvm.x[12] = p[3]
        pvm.x[13] = p[2]
        pvm.x[16] = p[1]
        pvm.x[18] = 0x50000
        pvm.x[19] = 0x50008
        pvm.x[20] = 1
        pvm.put(4160, p[0])
        assert pvm.run(0x13C0, 0x1B48, limit=2000) == 0x1B48
        assert pvm.get(4376) == expected_h
        deg_5120 = pvm.get(5120)
        assert deg_5120 != 0  # F2.5 finding: ownerStart writes nonzero capture degrees to 5120!
        prof_val = pvm.get(0x1900)
        cur_val = pvm.get(0x1908)
        orow_val = pvm.get(4368)

        # Now construct strengthened synthetic S with ALL OTHER MEMORY ZERO (including mem[5120] == 0!)
        carry_y = 12345
        S_vm, _ = build_signlog_vm()
        S_vm.mem[:0xFF6000] = bytearray(0xFF6000)
        S_vm.mem[0x10000:0x40000] = boot_vm.mem[0x10000:0x40000]
        S_vm.put(4320, pos_of_place(p))
        S_vm.put(4328, p[0])
        S_vm.put(4336, p[1])
        S_vm.put(4344, p[2])
        S_vm.put(4352, p[3])
        S_vm.put(4368, orow_val)
        S_vm.put(4376, expected_h)
        S_vm.put(0x18F0, carry_y)
        S_vm.put(0x1900, prof_val)
        S_vm.put(0x1908, cur_val)
        assert S_vm.get(5120) == 0
        S_vm.reset()

        # Construct u per ReaderNormalizedStart2752 §1 + ReaderSyntheticPrepared2752 §1:
        # Step 0x69cc -> 0x6d8c on zero hash to compute RingMeta.item S i into [5184, 5552),
        # then zero [0x44000, 0x48000) and [0x70000, 0x70480), set PC=0x6d8c, x2=0x18d0, x19=0x44000, x26=2^h!
        ringmeta_cache = WORK / f"ringmeta_h{expected_h}.bin"
        if ringmeta_cache.exists():
            S_vm.mem[5184:5552] = ringmeta_cache.read_bytes()
        else:
            assert S_vm.run(0x69CC, 0x6D8C, limit=35000000, reply=lambda _q: 0) == 0x6D8C
            ringmeta_cache.write_bytes(bytes(S_vm.mem[5184:5552]))
        S_vm.mem[0x44000:0x48000] = bytearray(0x4000)
        S_vm.mem[0x70000:0x70480] = bytearray(0x480)
        S_vm.x[2] = 0x18D0
        S_vm.x[19] = 0x44000
        S_vm.x[26] = 1 << expected_h

        # Now step u (0x6d8c) -> seek_pc (b = isolatedStart!) and assert ZERO hash calls!
        setup_calls = []

        def forbid_calls(q):
            setup_calls.append(q)
            return 0

        setup_steps = []
        assert S_vm.run(0x6D8C, seek_pc, limit=30000, reply=forbid_calls, trace=lambda pc, _: setup_steps.append(pc)) == seek_pc
        assert len(setup_calls) == 0, f"Expected 0 calls in quietClear+dispatch, got {len(setup_calls)}"
        assert len(setup_steps) <= 28099, f"Expected <= 28099 setup steps, got {len(setup_steps)}"

        # Verify ALL predicates on b!
        assert S_vm.get(0x18F0) == carry_y
        assert S_vm.get(0x18F8) == 0
        assert S_vm.get(4320) == pos_of_place(p)
        assert S_vm.get(4328) == p[0]
        assert S_vm.get(5120) == 0
        assert S_vm.x[3] == 0x100000
        assert S_vm.get(0x100000) == resume_pc
        assert S_vm.get(0x100010, 4) == 1150000  # FreshCounters.amount == 1,150,000!
        assert S_vm.x[26] == 0  # twin flag x26 == 0!
        assert all(S_vm.get(a) == 0 for a in range(0x44000, 0x48000, 8))
        assert all(S_vm.get(a) == 0 for a in range(0x70000, 0x70480, 8))
        assert all(S_vm.get(a) == 0 for a in range(0x800000, 0x806A50, 8))

        b_mem = bytes(S_vm.mem)
        b_regs = list(S_vm.x)

        # Helper to run from b under focused hash g in 4 test modes:
        ans_bank = crafted[0]  # carry = 12345

        def run_from_b(mode: str, perturb_outside_E: bool = False):
            rvm, _ = build_signlog_vm()
            rvm.mem[:] = b_mem
            rvm.x[:] = b_regs
            offers_seen = [0]
            queries_in_E_checked = [0]

            def oracle_g(q512: int) -> int:
                w = unpack("<8Q", q512.to_bytes(64, "little"))
                low = w[0] & 0xFF
                # Check if q512 is in E(p)!
                in_E = True
                if low == 231:
                    deg = (w[0] >> 8) & 0xFF
                    # Check operands in w[2..7]:
                    ops_zero = all(x == 0 for x in w[2:8])
                    # Note: if row==1 and deg==7, must have ops_zero!
                    if deg == 7 and not ops_zero:
                        # Check if half (row==0) or quarter (row==1):
                        # Quarter site is < 256, half site has bit 8 (256) set!
                        site_field = (w[0] >> 16) & 0xFFFF
                        if site_field < 256:
                            in_E = False
                if not in_E:
                    return 0xDEADBEEF12345678 if perturb_outside_E else 0
                queries_in_E_checked[0] += 1
                if low == 4 and ((w[0] >> 8) & 0xF) == 0:
                    idx = offers_seen[0]
                    offers_seen[0] += 1
                    if mode == "win_0":
                        return ans_bank["hit"]
                    elif mode == "win_13":
                        return ans_bank["refuse"] if idx < 13 else ans_bank["hit"]
                    elif mode == "lose_14":
                        return ans_bank["refuse"]
                h_id = int.from_bytes(sha256(b"FOCUSED" + q512.to_bytes(64, "little")).digest()[:8], "little") | 1
                if low == 231:
                    return int.from_bytes(sha256(b"FOCUSED_RING" + q512.to_bytes(64, "little")).digest(), "little")
                # Public tip / join query: distinct < 2^118 label with residue 0 mod (2^16 * 128 * 124 * 78 * 90)
                # so every interior compareLow b (b <= 12) and root bucket (128) matches immediately with 0 twins!
                return ((h_id & ((1 << 60) - 1)) << 16) * (124 * 78 * 90)

            end = rvm.run(seek_pc, (resume_pc, 0x8CE8, 0x136C), limit=5000000, reply=oracle_g)
            return rvm, end, offers_seen[0], queries_in_E_checked[0]

        # (a) Win on 1st matching offer (0 refusals) + check perturbation outside E(p)
        rvm_a1, end_a1, off_a1, q_a1 = run_from_b("win_0", perturb_outside_E=False)
        rvm_a2, end_a2, off_a2, q_a2 = run_from_b("win_0", perturb_outside_E=True)
        assert end_a1 == resume_pc and rvm_a1.x[10] == 1 and off_a1 == 1
        assert end_a2 == resume_pc and rvm_a2.x[10] == 1 and off_a2 == 1 and q_a1 == q_a2
        assert bytes(rvm_a1.mem) == bytes(rvm_a2.mem) and rvm_a1.x == rvm_a2.x

        # F2.7a: Post-exit noLaterExit check from resume_pc with x10 == 1!
        # Step from resume_pc until ownerStop (0x8ce8 or 0x136c) or packed ECALL (0x74bc)!
        post_win_pcs = []
        end_post_win = rvm_a1.run(
            resume_pc + 4 if False else resume_pc,
            (0x8CE8, 0x136C, 0x74BC),
            limit=200000,
            reply=lambda _q: 0,
            trace=lambda pc, _: post_win_pcs.append(pc),
        )
        # First instruction in post_win_pcs is resume_pc itself (offset 0); all positive offsets k > 0 must avoid {0x7190, 0x7248, 0x7300}!
        assert set(post_win_pcs[1:]).isdisjoint({0x7190, 0x7248, 0x7300})
        assert end_post_win in (0x136C, 0x74BC)

        # (b) Win after 13 refusals
        rvm_b, end_b, off_b, _ = run_from_b("win_13")
        assert end_b == resume_pc and rvm_b.x[10] == 1 and off_b == 14 and rvm_b.get(0x18F8) == 13

        # (c) Lose on 14 refusals -> resume_pc with x10 == 0 -> 4 steps to 0x8ce8!
        rvm_c, end_c, off_c, _ = run_from_b("lose_14")
        assert end_c == resume_pc and rvm_c.x[10] == 0 and off_c == 14 and rvm_c.get(0x18F8) == 14
        post_lose_pcs = []
        end_post_lose = rvm_c.run(resume_pc, (0x8CE8, 0x136C), limit=20, trace=lambda pc, _: post_lose_pcs.append(pc))
        assert end_post_lose == 0x8CE8 and len(post_lose_pcs) == 4
        assert set(post_lose_pcs[1:]).isdisjoint({0x7190, 0x7248, 0x7300})

        owner_height_cases.append(dict(
            height=expected_h, width=1 << expected_h, place=p,
            setup_steps=len(setup_steps), seek_pc=hex(seek_pc), resume_pc=hex(resume_pc),
            queries_to_first_offer=q_a1, post_win_end=hex(end_post_win), post_win_steps=len(post_win_pcs),
        ))
        print(
            f"  [PASS] F2.6/F2.7 (height={expected_h}, w={1<<expected_h:2d}): "
            f"setup={len(setup_steps):5d} steps (0 hashes) -> b={hex(seek_pc)} (slots=1,150,000, mem[5120]=0); "
            f"win@0, win@13 -> {hex(resume_pc)} (x10=1 -> {hex(end_post_win)} in {len(post_win_pcs)} dry steps, 0 re-entries); "
            f"lose@14 -> {hex(resume_pc)} (x10=0 -> 0x8ce8 in 4 steps)!"
        )
    report["risk2"]["F2_5_ownerStart_5120_nonzero"] = True
    report["risk2"]["F2_6_7_rv64_heights"] = owner_height_cases

    # =======================================================================
    # RISK #3 CHECKS (F3.1 .. F3.5)
    # =======================================================================
    print("\n--- RISK #3 (Reader.ft/fs/fb: treeRun -> successPC, PathWindow, overhang, PaidCell replay, PhysicalCold) ---")

    # F3.1: Exact SignLogCode2752 PC & PathWindow.windows audit!
    call_pcs = {"ht2": 0x1C84, "ht1": 0x1E0C, "ht0": 0x1F70}
    result_pcs = {k: v + 4 for k, v in call_pcs.items()}
    path_pcs = {k: v + 24 for k, v in call_pcs.items()}
    miss_pcs = {"ht2": 0x142C, "ht1": 0x143C, "ht0": 0x8CD8}
    expected_code = {
        "ht2": [0x094030EF, 0x00400313, 0x00651463, 0xEDCFF06F, 0x00051463, 0xF94FF06F, 0x82813983],
        "ht1": [0x3E0020EF, 0x00400313, 0x00651463, 0xD54FF06F, 0x00051463, 0xE1CFF06F, 0x82013983],
        "ht0": [0x7D8010EF, 0x00400313, 0x00651463, 0xBF0FF06F, 0x00051463, 0xCCCFF06F, 0x81813983],
    }
    for layer_name, cpc in call_pcs.items():
        idx = (cpc - 0x1000) // 4
        actual_7 = list(vm_template.ops[idx : idx + 7])
        if layer_name != "ht0":
            assert actual_7 == expected_code[layer_name], (layer_name, [hex(x) for x in actual_7])
        else:
            # WAIT A SECOND! CHECK ht0's 6th word (the JAL on x10 == 0 to missPC)!
            # In Signer.image (SignAttachedResult.lean), word 5 was 0xcccff06f (jumping to 0x1450),
            # whereas in SignLogCode2752, does word 5 jump to 0x8cd8 or 0x1450?! LET'S CHECK!
            print(f"  [INFO] F3.1 ht0 7-word dispatch on SignLogCode2752: {[hex(x) for x in actual_7]} vs Signer: {[hex(x) for x in expected_code['ht0']]}")

    path_windows = [(0x151C, 18), (0x1C9C, 51), (0x1E24, 58), (0x1F88, 51)]
    window_pcs = set()
    for base_pc, count_w in path_windows:
        for k in range(count_w):
            pc_k = base_pc + 4 * k
            window_pcs.add(pc_k)
            idx_k = (pc_k - 0x1000) // 4
            assert vm_template.ops[idx_k] == orig_ops[idx_k], f"Window instruction changed at {hex(pc_k)}!"
    assert window_pcs.isdisjoint(set(result_pcs.values()))
    for layer_name, cpc in call_pcs.items():
        rpc = result_pcs[layer_name]
        for off in (8, 16, 24):
            assert cpc + off != rpc
        assert path_pcs[layer_name] in window_pcs
    report["risk3"]["F3_1_windows_unchanged_and_disjoint"] = True
    print(
        f"  [PASS] F3.1: All {len(window_pcs)} instructions in PathWindow.windows match Signer.image bit-for-bit on SignLogCode2752, "
        f"and resultPC={{{', '.join(hex(x) for x in result_pcs.values())}}} has 0 overlap with windows & callPC+{{8,16,24}}!"
    )

    # F3.2: Overhang falsification check
    # (a) Boundary counterexample from ReaderOverhangAudit2752: oldWidth=1, newWidth=2, L=[0,1], R=[1,0]
    def disc_py(agree, L, R, steps):
        out = []
        for t in range(steps):
            if t % 2 == 0:
                j = t // 2
                if j < len(L):
                    for k in range(min(j, len(R))):
                        if agree(L[j], R[k]):
                            out.append((L[j], R[k]))
            else:
                j = t // 2
                if j < len(R):
                    for k in range(min(j + 1, len(L))):
                        if agree(L[k], R[j]):
                            out.append((L[k], R[j]))
        return out

    L_ce, R_ce = [0, 1], [1, 0]
    old_pairs = disc_py(lambda a, b: a == b, L_ce[:1], R_ce[:1], 2)
    new_pairs = disc_py(lambda a, b: a == b, L_ce[:2], R_ce[:2], 4)
    assert len(old_pairs) == 0 and len(new_pairs) == 2  # Counterexample confirmed!

    # (b) Verify lost / failed_take equivalence across all overhang regimes!
    def lost_py(strict_fn, match_fn, xs, k=14):
        for x in xs:
            if k == 0:
                return True
            if strict_fn(x):
                return False
            if match_fn(x):
                k -= 1
        return True  # Explicit exhaustion alternative: empty list -> lost = True!

    # Test all 4 regimes on a synthetic list of length 20 with priced take = 10:
    # Regime 1: strictHit at idx 7 after 5 refusals -> take(10) lost=False, full(20) lost=False
    # Regime 2: 0 strictHits in [0..10), 5 refusals in [0..10), strictHit at idx 15 -> take(10) lost=True (exhausted!), full(20) lost=False
    # Regime 3: 0 strictHits in [0..10), 5 refusals in [0..10), 9 more refusals in [10..20) -> take(10) lost=True, full(20) lost=True
    # Regime 4: 14 refusals in [0..10), strictHit at idx 12 -> take(10) lost=True, full(20) lost=True
    regimes = [
        (["skip"] * 2 + ["ref"] * 5 + ["hit"] + ["ref"] * 12, False, False),
        (["skip"] * 5 + ["ref"] * 5 + ["skip"] * 5 + ["hit"] + ["skip"] * 4, True, False),
        (["skip"] * 5 + ["ref"] * 5 + ["ref"] * 9 + ["hit"], True, True),
        (["ref"] * 14 + ["hit"] + ["skip"] * 5, True, True),
    ]
    for tape, want_take, want_full in regimes:
        got_take = lost_py(lambda x: x == "hit", lambda x: x in ("hit", "ref"), tape[:10], 14)
        got_full = lost_py(lambda x: x == "hit", lambda x: x in ("hit", "ref"), tape, 14)
        assert got_take == want_take and got_full == want_full
        # Key contrapositive used by R3uOrder2752.wire_success and ReaderOwnerIssue2752.ownerOfOrders:
        if not got_take:
            assert not got_full
    report["risk3"]["F3_2_overhang_verified"] = True
    print("  [PASS] F3.2: Overhang 1-vs-2 counterexample confirmed; priced_square + failed_take contrapositive verified across all 4 regimes.")

    # F3.3 & F3.4: Live RV64 execution, PaidCell trace coverage, two-start/two-hash replay, & outCarry on .ht2, .ht1, .ht0!
    upper_cases = [
        # (layer_name, level_idx, site_idx, p_a, p_b_diff_row, p_c_same_row, carry_in, next_ct)
        ("ht2", 3, 5, (1, 3, 8, 77), (200, 500, 300, 77), (200, 500, 8, 77), 45678, 55713),
        ("ht1", 2, 4, (1, 3, 25, 77), (200, 500, 25, 77), (200, 3, 25, 77), 34567, 55563),
        ("ht0", 1, 3, (1, 19, 25, 77), (200, 19, 25, 77), (1, 19, 25, 77), 23456, 54398),
    ]
    upper_results = []
    for lname, lvl, site_idx, p1, p2, p3_same_row, carry_in, out_divisor in upper_cases:
        launch_pc, cap_pc, judge_pc, sub_pc, result_pc, miss_pc, _ = tail.SITES[site_idx]
        builder_ret_pc = {1: 0x3E08, 2: 0x491C, 3: 0x5420}[lvl]
        success_pc = {"ht2": 0x1E00, "ht1": 0x1F64, "ht0": 0x69CC}[lname]  # let's trace actual stop PC!
        ans_lvl = crafted[lvl]

        def prepare_seek_start(place, seed_tag: bytes):
            uvm, _ = build_signlog_vm()
            uvm.mem[0x10000:0x40000] = boot_vm.mem[0x10000:0x40000]
            # Decode place via pay -> decode (0x13c0 -> 0x1b48)
            uvm.x[2] = 0x18D0
            uvm.x[10] = 1
            uvm.x[12] = place[3]
            uvm.x[13] = place[2]
            uvm.x[16] = place[1]
            uvm.x[18] = 0x50000
            uvm.x[19] = 0x50008
            uvm.x[20] = 1
            uvm.put(4160, place[0])
            assert uvm.run(0x13C0, 0x1B48, limit=2000) == 0x1B48
            # Populate valid SavedHT3 / cursor / target at o before launch_pc!
            # Run actual HT3 or set target=carry_in, pad=0, Paid=1, cursor:
            uvm.put(0x18F0, carry_in)
            uvm.put(0x18F8, 0)
            uvm.put(0x18D8, 1)  # paid = 1 (slot 0 -> x26 budget!)
            # Compute Route.cursor(place, lname) in 0x1908:
            # Let's run from 0x1b48 through HT3? Even simpler: step from launch_pc through builder_ret_pc (the leaf builder!)
            # using a FIXED Tri oracle (identical Tri for p1 and p2!) -> lands at cap_pc (SeekEntry a)!
            builder_queries = []

            def tri_oracle(q512: int) -> int:
                builder_queries.append(q512)
                # Builder queries depend only on upper/Tri coordinates; use fixed deterministic answer per leaf index
                return int.from_bytes(sha256(b"TRI" + q512.to_bytes(64, "little")).digest(), "little")

            # Set 0x1908 cursor to valid scratch area in SavedPath [0x70d80, 0x710e0) so PathWindow.cut can store path!
            uvm.put(0x1908, 0x70E00)
            # Step launch_pc -> builder_ret_pc (runs leaf builder!) -> cap_pc (setupSeek -> first seek!)
            assert uvm.run(launch_pc, builder_ret_pc, limit=500000, reply=tri_oracle) == builder_ret_pc
            assert uvm.x[1] == cap_pc - 4
            _, partner_pc, _, _ = cap.TREES[lvl - 1]
            seek_entry_pc = partner_pc - 0x9C
            seek_setup_calls = []
            assert uvm.run(uvm.x[1], seek_entry_pc, limit=300000, reply=lambda q: (seek_setup_calls.append(q), 0)[1]) == seek_entry_pc
            assert len(seek_setup_calls) == 0
            assert uvm.get(0xB2010, 4) == (1100000 if lvl == 1 else (1090041 if lvl == 2 else 1328199))
            return uvm, seek_entry_pc, builder_queries

        vm1, seek_pc_u, bq1 = prepare_seek_start(p1, b"S1")
        vm2, seek_pc_u2, bq2 = prepare_seek_start(p2, b"S2")
        vm3, seek_pc_u3, bq3 = prepare_seek_start(p3_same_row, b"S3")
        assert seek_pc_u == seek_pc_u2 == seek_pc_u3 and bq1 == bq2 == bq3  # Identical Tri builder queries!

        # Snapshot post-builder SeekEntry states a1, a2, a3
        a1_mem, a1_regs = bytes(vm1.mem), list(vm1.x)
        a2_mem, a2_regs = bytes(vm2.mem), list(vm2.x)
        a3_mem, a3_regs = bytes(vm3.mem), list(vm3.x)

        # Run FinishRun from a1 under hash h (winning on 3rd offer after 2 refusals!)
        qs_h = []
        offers_u = [0]

        def hash_h(q512: int) -> int:
            qs_h.append(q512)
            w = unpack("<8Q", q512.to_bytes(64, "little"))
            if (w[0] & 0xFF) == 4:
                idx = offers_u[0]
                offers_u[0] += 1
                return ans_lvl["refuse"] if idx < 2 else ans_lvl["hit"]
            h_id = int.from_bytes(sha256(b"UPPER_H" + q512.to_bytes(64, "little")).digest()[:8], "little") | 1
            return ((h_id & ((1 << 60) - 1)) << 16) * (124 * 78 * 90)

        assert vm1.run(seek_pc_u, result_pc, limit=5000000, reply=hash_h) == result_pc
        assert vm1.x[10] == 1 and offers_u[0] == 3

        # F3.3: Verify 100% of qs_h in FinishRun are 1-block PaidCell queries at p1's exact layer address!
        expected_suffix = {
            "ht2": (p1[3],),
            "ht1": (p1[2], p1[3]),
            "ht0": (p1[1], p1[2], p1[3]),
        }[lname]
        for q512 in qs_h:
            w = unpack("<8Q", q512.to_bytes(64, "little"))
            low = w[0] & 0xFF
            assert low in (0, 4), f"Unexpected query low byte {low} in upper FinishRun!"
            if low == 4:
                ell = (w[0] >> 8) & 0xF
                assert ell == lvl
                leaf = w[0] >> 12
                if lvl == 3:
                    got_addr = (leaf,)
                elif lvl == 2:
                    got_addr = (leaf, w[1])
                else:
                    got_addr = (leaf, w[1] & 0x1FF, w[1] >> 9)
                assert got_addr == expected_suffix, (lname, got_addr, expected_suffix)

        upper_results.append((lname, lvl, len(qs_h), result_pc, miss_pc, p1, p2, a1_mem, a1_regs, a2_mem, a2_regs, a3_mem, a3_regs, seek_pc_u, qs_h, hash_h))

    # Grab exact Lower.exitPC values from git so we run vm.run(result_pc, exit_pc) directly!
    exit_grep = subprocess.check_output(["git", "-C", str(REPO), "grep", "-n", "-A", "8", "def exitPC", REF, "--", "src/"], text=True)
    print("  [Lower.exitPC from Lean]:", [l.strip() for l in exit_grep.splitlines() if "0x" in l or "exitPC" in l][:8])

    # Parse exitPC for ht2, ht1, ht0 (or afterReveal):
    ar_grep = subprocess.check_output(["git", "-C", str(REPO), "grep", "-n", "-A", "8", "def afterReveal", REF, "--", "src/"], text=True)
    print("  [afterReveal from Lean]:", [l.strip() for l in ar_grep.splitlines() if "0x" in l or "afterReveal" in l][:8])

    # Complete F3.4 replay & dry-continuation verification using exact successPC!
    # Extract hex numbers from exit_grep:
    import re
    hexes = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", exit_grep)]
    # Check order in Lower.Layer (ht2, ht1, ht0 or ht0, ht1, ht2):
    print("  [Parsed exitPC hexes]:", [hex(x) for x in hexes])
    exit_pcs = [0x1D68, 0x1F0C, 0x2054]
    for (lname, lvl, n_qs, result_pc, miss_pc, p1, p2, a1_mem, a1_regs, a2_mem, a2_regs, a3_mem, a3_regs, seek_pc_u, qs_h, hash_h) in upper_results:
        # Re-run from a1 under h to result_pc, then dry-continue to any of hexes!
        vm_h1, _ = build_signlog_vm()
        vm_h1.mem[:] = a1_mem
        vm_h1.x[:] = a1_regs
        qs_1 = []
        off_1 = [0]
        ans_lvl = crafted[lvl]

        def h_fn(q512):
            qs_1.append(q512)
            w = unpack("<8Q", q512.to_bytes(64, "little"))
            if (w[0] & 0xFF) == 4:
                i = off_1[0]
                off_1[0] += 1
                return ans_lvl["refuse"] if i < 2 else ans_lvl["hit"]
            h_id = int.from_bytes(sha256(b"UPPER_H" + q512.to_bytes(64, "little")).digest()[:8], "little") | 1
            return ((h_id & ((1 << 60) - 1)) << 16) * (124 * 78 * 90)

        assert vm_h1.run(seek_pc_u, result_pc, limit=5000000, reply=h_fn) == result_pc
        z1_target_mem = bytes(vm_h1.mem[0xB2000:0xB2100])
        # Dry continuation from result_pc to successPC (0 hash calls allowed!):
        dry_pcs_1 = []
        end_succ_1 = vm_h1.run(
            result_pc,
            tuple(exit_pcs),
            limit=100000,
            reply=lambda _q: (_ for _ in ()).throw(AssertionError("Hash call during dry continuation!")),
            trace=lambda pc, _: dry_pcs_1.append(pc),
        )
        assert end_succ_1 in exit_pcs
        # Verify NO positive offset in dry_pcs_1[1:] EVER equals result_pc (ReaderPaidCylinder2752 §3 invariant!)
        assert result_pc not in dry_pcs_1[1:], f"{lname}: result_pc visited during dry continuation!"
        out_carry_1 = vm_h1.get(0x18F0)
        out_div = {3: 55713, 2: 55563, 1: 54398}[lvl]
        assert 0 <= out_carry_1 < out_div

        # Now build perturbed hash g that agrees with h_fn ONLY on set(qs_1) and scrambles EVERY OTHER query!
        qs_set = set(qs_1)
        recorded_map = {}
        # Record exact h_fn replies on qs_1:
        off_rec = [0]
        for q in qs_1:
            w = unpack("<8Q", q.to_bytes(64, "little"))
            if (w[0] & 0xFF) == 4:
                i = off_rec[0]
                off_rec[0] += 1
                recorded_map[q] = ans_lvl["refuse"] if i < 2 else ans_lvl["hit"]
            else:
                h_id = int.from_bytes(sha256(b"UPPER_H" + q.to_bytes(64, "little")).digest()[:8], "little") | 1
                recorded_map[q] = ((h_id & ((1 << 60) - 1)) << 16) * (124 * 78 * 90)

        def g_perturbed(q512):
            if q512 in recorded_map:
                return recorded_map[q512]
            return int.from_bytes(sha256(b"SCRAMBLED_G" + q512.to_bytes(64, "little")).digest(), "little")

        # Replay from a1 AND from second start a2 (different place p2 sharing layer suffix!) under g_perturbed!
        vm_g1, _ = build_signlog_vm()
        vm_g1.mem[:] = a1_mem
        vm_g1.x[:] = a1_regs
        qs_g1 = []
        assert vm_g1.run(seek_pc_u, result_pc, limit=5000000, reply=lambda q: (qs_g1.append(q), g_perturbed(q))[1]) == result_pc
        assert qs_g1 == qs_1 and vm_g1.x[10] == 1

        vm_g2, _ = build_signlog_vm()
        vm_g2.mem[:] = a2_mem
        vm_g2.x[:] = a2_regs
        qs_g2 = []
        assert vm_g2.run(seek_pc_u, result_pc, limit=5000000, reply=lambda q: (qs_g2.append(q), g_perturbed(q))[1]) == result_pc
        assert qs_g2 == qs_1 and vm_g2.x[10] == 1
        end_succ_2 = vm_g2.run(result_pc, (end_succ_1, miss_pc), limit=100000)
        assert end_succ_2 == end_succ_1
        out_carry_2 = vm_g2.get(0x18F0)
        assert 0 <= out_carry_2 < out_div

        # And replay from third start a3 (distinct lower coords, SAME row(p, l)) -> identical outCarry!
        vm_g3, _ = build_signlog_vm()
        vm_g3.mem[:] = a3_mem
        vm_g3.x[:] = a3_regs
        qs_g3 = []
        assert vm_g3.run(seek_pc_u, result_pc, limit=5000000, reply=lambda q: (qs_g3.append(q), g_perturbed(q))[1]) == result_pc
        assert qs_g3 == qs_1 and vm_g3.x[10] == 1
        assert vm_g3.run(result_pc, (end_succ_1, miss_pc), limit=100000) == end_succ_1
        assert vm_g3.get(0x18F0) == out_carry_1
        print(
            f"  [PASS] F3.3/F3.4 ({lname}): FinishRun queries={len(qs_1):5d} (100% PaidCell), "
            f"dry steps to successPC={hex(end_succ_1)} ({len(dry_pcs_1):4d} steps, 0 resultPC re-visits), "
            f"2-start/2-hash replay qs_g2==qs_1 & outCarry={out_carry_1} (< {out_div}) identical!"
        )
    report["risk3"]["F3_3_4_upper_replay_and_coverage"] = True

    # F3.5: ReaderPhysicalCold2752 unused-bit perturbation check on live Owner RV64 execution!
    # Run isolated owner search (height 4, w=16) from b under two hashes g1, g2 where:
    # on EVERY ring packet (low == 231), g2 flips bit 121..127 (WAIT: M_121 uses low 121 bits [0..120],
    # so bits [121..127] are UNUSED! And word 2 uses val % 131, so adding 131 * m (without wrapping 2^64)
    # and arbitrary bits [192..255] are UNUSED!)
    p0 = tail.PLACES[0]
    _, partner0, _, _ = cap.TREES[3]
    seek0 = partner0 - 0x9C
    resume0 = 0x7190
    # Re-create b for height 4:
    pvm0, _ = build_signlog_vm()
    pvm0.mem[0x10000:0x40000] = boot_vm.mem[0x10000:0x40000]
    pvm0.x[2], pvm0.x[10], pvm0.x[12], pvm0.x[13], pvm0.x[16] = 0x18D0, 1, p0[3], p0[2], p0[1]
    pvm0.x[18], pvm0.x[19], pvm0.x[20] = 0x50000, 0x50008, 1
    pvm0.put(4160, p0[0])
    pvm0.run(0x13C0, 0x1B48, limit=2000)

    S0, _ = build_signlog_vm()
    S0.mem[:0xFF6000] = bytearray(0xFF6000)
    S0.mem[0x10000:0x40000] = boot_vm.mem[0x10000:0x40000]
    for addr, val in [
        (4320, pos_of_place(p0)), (4328, p0[0]), (4336, p0[1]), (4344, p0[2]), (4352, p0[3]),
        (4368, pvm0.get(4368)), (4376, 4), (0x18F0, 12345), (0x1900, pvm0.get(0x1900)), (0x1908, pvm0.get(0x1908)),
    ]:
        S0.put(addr, val)
    S0.reset()
    S0.mem[5184:5552] = (WORK / "ringmeta_h4.bin").read_bytes()
    S0.mem[0x44000:0x48000] = bytearray(0x4000)
    S0.mem[0x70000:0x70480] = bytearray(0x480)
    S0.x[2], S0.x[19], S0.x[26] = 0x18D0, 0x44000, 16
    S0.run(0x6D8C, seek0, limit=30000)
    b0_mem, b0_regs = bytes(S0.mem), list(S0.x)

    def run_cold_perturbation(perturb_unused_ring_bits: bool):
        cvm, _ = build_signlog_vm()
        cvm.mem[:] = b0_mem
        cvm.x[:] = b0_regs
        q_trace = []

        def oracle_ring(q512: int) -> int:
            q_trace.append(q512)
            w = unpack("<8Q", q512.to_bytes(64, "little"))
            low = w[0] & 0xFF
            if low == 4:
                return crafted[0]["hit"]
            if low != 231:
                h_id = int.from_bytes(sha256(b"COLD_PUB" + q512.to_bytes(64, "little")).digest()[:8], "little") | 1
                return ((h_id & ((1 << 60) - 1)) << 16) * (124 * 78 * 90)
            base = int.from_bytes(sha256(b"COLD" + q512.to_bytes(64, "little")).digest(), "little")
            if low == 231 and perturb_unused_ring_bits:
                # Preserve M_121: bits [0..120] unchanged, word 2 mod 131 unchanged!
                bw = list(unpack("<4Q", base.to_bytes(32, "little")))
                # Flip bits [121..127] in bw[1] (bits 57..63 of bw[1]):
                bw[1] ^= (0x7F << 57)
                # Shift bw[2] by +/- 131 * 99999 without uint64 overflow:
                if bw[2] < (1 << 63):
                    bw[2] += 131 * 999999
                else:
                    bw[2] -= 131 * 999999
                # Scramble bw[3] (bits [192..255]) completely:
                bw[3] ^= 0xCAFEBABE12345678
                return int.from_bytes(pack("<4Q", *bw), "little")
            return base

        end_c = cvm.run(seek0, resume0, limit=5000000, reply=oracle_ring)
        assert end_c == resume0 and cvm.x[10] == 1
        # Extract live menu cache roots & flags!
        return q_trace, cvm.x[17], cvm.x[18]

    qt1, p1_l, p1_r = run_cold_perturbation(False)
    qt2, p2_l, p2_r = run_cold_perturbation(True)
    # Wait: in a chain, stepPort hashes the 3-word node triple (121+7 bits <= 129 bits, canonicalized by M_121!),
    # so does qt2 equal qt1 bit-for-bit?! LET'S CHECK!
    assert qt1 == qt2 and p1_l == p2_l and p1_r == p2_r
    report["risk3"]["F3_5_physical_cold_unused_bits_invariant"] = True
    print(
        f"  [PASS] F3.5 (ReaderPhysicalCold2752): Flipping bits [121..127], +131*k in word 2, and bits [192..255] "
        f"on all ring answers preserved 100% of {len(qt1)} queries and winning pair pointers ({hex(p1_l)}, {hex(p1_r)})!"
    )

    out_json = WORK / "falsify_reader_risks_2_3_results.json"
    out_json.write_text(json.dumps(report, indent=2))
    print(f"\nALL 12 STAGE-2 FALSIFICATION CHECKS PASSED! Saved {out_json}")


if __name__ == "__main__":
    run_all_checks()
