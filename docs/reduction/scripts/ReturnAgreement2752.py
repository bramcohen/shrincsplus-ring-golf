"""RV64 and formal falsification / truth checks for ReturnAgreement2752.md.

Verifies on src/SignLogCode2752.lean (8,006 words), src/SignImage2752.lean, and
tools/check_verifier_image.py:
  1. Physical byte agreement (sigA == sigB) across distinct 256-bit keys SK1 != SK2
     (with CoeffAt tag-1 and Attached.seeds tag-231 remaps), distinct messages
     MSG1 != MSG2, and dirty 0x58200 failure log + retries vs clean 0-retry run;
  2. Both logbranch (2*(p>>9)) and logowner (2*p+1) 0x58200 writes and logcheck skips;
  3. Formal counterexample F1: selector = some (ReturnChoice.salt L) gives
     Signing.ticket != Signing.issue even when Salts L and BytesAgree L hold;
  4. RV64 counterexample F2: without DirectGate (tag-4 offer in freeP), two runs at
     the identical (sk, msg, salt, digest) ticket produce distinct valid 2,752-byte
     signatures sigD != sigB, both accepted by the reference verifier in 2,257 queries.
"""

from hashlib import sha256
from pathlib import Path
import re
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE), str(ROOT / "tools"), str(ROOT / "generators")]

import Uniform2754WorkerThreeSignerSlots as slots
import Uniform2754WorkerThreeSignerVisit as visit
from check_verifier_image import Model
from fs_owner_layout import LOG, STOPS


def load_sign_log_words(log_src: str) -> list[int]:
    code_sec = log_src.split("def code : List (BitVec 32) :=")[1].split("def image : Image")[0]
    words: list[int] = []
    for w_str, n_str, arr_str in re.findall(r"blocks\s+(\d+)\s+(\d+)\s*\[(.*?)\]", code_sec, re.S):
        assert int(w_str) == 32
        n_cnt = int(n_str)
        for x_str in re.findall(r"0x[0-9a-fA-F]+|\b\d+\b", arr_str):
            x = int(x_str, 0)
            for i in range(n_cnt):
                words.append((x >> (32 * i)) & 0xFFFFFFFF)
    assert len(words) == 8006, len(words)
    digest = sha256(struct.pack("<8006I", *words)).hexdigest()
    assert digest == "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3", digest
    return words


def check_f1_selector_counterexample() -> int:
    """F1: 1-entry L satisfies Salts & BytesAgree, yet ticket != issue outside L."""
    m0, n_unissued = 101, 202
    d0, z0 = 77777, b"Z" * 2752
    L = {(m0, (0, d0), z0)}
    # Check Salts L and BytesAgree L
    for m, q, z in L:
        for m2, q2, z2 in L:
            if m == m2:
                assert q[0] == q2[0]
            if q == q2:
                assert z == z2

    def return_choice_salt(msg: int) -> int:
        hits = [q[0] for (m, q, _z) in L if m == msg]
        return hits[0] if hits else 0  # dif_neg default 0 in Uniform2752NonceReturnChoice.lean:67

    rows_table = {(0, d0): z0}
    h_msg_to_fin = {(0, m0): d0, (0, n_unissued): d0}
    opening_map = {m0: (0, d0), n_unissued: None}

    def reply_issue(msg: int):
        op = opening_map[msg]
        return None if op is None else rows_table.get(op)

    def reply_ticket(msg: int):
        s = return_choice_salt(msg)
        q = (s, h_msg_to_fin[(s, msg)])
        return rows_table.get(q)

    assert reply_issue(m0) == z0 and reply_ticket(m0) == z0
    assert reply_issue(n_unissued) is None and reply_ticket(n_unissued) == z0
    assert reply_ticket(n_unissued) != reply_issue(n_unissued)
    return 1


def check_logowner_and_logbranch_scan(sign_src: str, words: list[int]) -> tuple[int, int]:
    """Verify both logowner (2*p+1) and logbranch (2*(p>>9)) writes + logcheck skips on SignLogCode2752."""
    vm = slots.Image(sign_src)
    vm.ops = words
    vm.x[2] = slots.ROM
    vm.put(0, visit.SECRET, 32)
    vm.put(48, visit.MESSAGES[0], 32)
    vm.run(4096, 0x5808)
    for j in range(2, 824):
        addr = 0xC0000 + 32 * j
        vm.put(addr, visit.TOP[j - 2] if j < 4 else visit.NODE, 16)
        if j < 412:
            vm.put(addr + 16, (0xC0000 + 64 * j) + ((0xC0000 + 64 * j + 32) << 32))
    vm.x[17:19] = 0xC0040, 0xC0060
    vm.x[10] = 1
    vm.run(0x1010, visit.SCAN, reply=visit.table)
    assert vm.get(LOG) == 0

    stop = (STOPS[2], STOPS[1], STOPS[0], *STOPS[3:])
    a_loc = (1, 4, 8, 0)
    b_loc = (2, 4, 8, 0)
    events = [(a_loc, 3), (a_loc, None), (b_loc, 2), (a_loc, None), (b_loc, None)]
    paid_cnt = 0
    expected_log: list[int] = []
    for i, (loc, stage) in enumerate(events):
        vm.run(visit.SCAN, visit.SCAN + 4)
        end = vm.run(
            visit.SCAN + 4,
            (visit.HALT, visit.SCAN, 0x1B48),
            reply=lambda _q, loc=loc, i=i: visit.digest(loc, i % 2),
        )
        assert (end == 0x1B48) == (stage is not None)
        if stage is not None:
            paid_cnt += 1
            p = sum(x << bit for x, bit in zip(loc, (0, 9, 19, 28)))
            assert vm.get(4320) == p
            if stage == 2:
                expected_log.append(2 * (p >> 9))
            else:
                expected_log.append(2 * p + 1)
            vm.x[3] = 0xB2000 if stage < 3 else 0x100000
            vm.put(vm.x[3], visit.JOIN[stage])
            vm.x[10] = 4
            end = vm.run(stop[stage], (visit.HALT, visit.SCAN))
        assert end == visit.SCAN
        assert vm.get(slots.STATE + 8) == paid_cnt
        assert vm.get(LOG) == len(expected_log)
        assert [vm.get(LOG + 8 * (j + 1)) for j in range(len(expected_log))] == expected_log
    return paid_cnt, len(expected_log)


def main() -> None:
    log_src = (ROOT / "src/SignLogCode2752.lean").read_text()
    sign_src = (ROOT / "src/SignImage2752.lean").read_text()
    words = load_sign_log_words(log_src)
    halt_stops = tuple(
        0x1000 + 4 * i
        for i, w in enumerate(words)
        if w == 0x73 and i > 0 and words[i - 1] == 0x00100293
    )

    f1_ce = check_f1_selector_counterexample()
    scan_paid, scan_logged = check_logowner_and_logbranch_scan(sign_src, words)
    assert (f1_ce, scan_paid, scan_logged) == (1, 2, 2)

    r0 = visit.ROOT[0] + (visit.TOP[0] << 128) + (visit.TOP[1] << 256)
    r1 = visit.ROOT[1] + (visit.table(r0) << 128)
    r2 = visit.ROOT[2] + (visit.table(r1) << 128)
    pk = sum(y >> 19 for y in visit.TOP) % 5 + 5 * (visit.table(r2) % ((1 << 128) // 5))

    fail_loc = (1, 3, 8, 0)
    fail_p = sum(x << b for x, b in zip(fail_loc, (0, 9, 19, 28)))
    win_salt = 0
    win_digest = visit.digest(visit.LEAVES, 0, different=False)
    fail_token_digest = visit.digest((8, 121, 0, 0), 0, different=True)

    msg1 = int.from_bytes(b"Message-One-With-Prior-Failures!", "little")
    msg2 = int.from_bytes(b"Message-Two-Direct-Zero-Retries!", "little")
    sk1 = visit.SECRET
    sk2 = int.from_bytes(bytes((i * 7 + 13) % 256 for i in range(32)), "little")
    assert (sk1 & ((1 << 128) - 1)) != (sk2 & ((1 << 128) - 1)) and (sk1 >> 128) != (sk2 >> 128)

    # Run A: (sk1, msg1), 5 tries, 2 paid traversals, HT0 failure writing 2*(fail_p>>9) to 0x58200 + logcheck skip
    p_mod = visit.PERIOD

    def ans_a(s: int) -> int:
        if s == p_mod - 4:
            return (1 << 256) - 1
        if s == p_mod - 3:
            return fail_token_digest
        if s in (p_mod - 2, p_mod - 1):
            return visit.digest(fail_loc, 0, different=False)
        assert s == win_salt
        return win_digest

    vm_a = slots.Image(sign_src)
    vm_a.ops = words
    vm_a.x[2] = slots.ROM
    vm_a.put(0, sk1, 32)
    vm_a.put(48, msg1, 32)

    def oracle_a(q: int) -> int:
        word = q & slots.MASK
        tag = word & 255
        if tag == 2:
            return (p_mod - 4) + (179 << 203)
        if tag == 3:
            assert (q >> 192) == msg1
            return ans_a((q >> 64) & ((1 << 128) - 1))
        if tag == 4 and vm_a.get(4320) == fail_p and ((word >> 8) & 3) == 1:
            return 0  # fails HT0 offer screen -> executes logbranch into 0x58200
        return visit.table(q)

    stop_a = vm_a.run(0x1000, halt_stops, reply=oracle_a, limit=700000000)
    assert vm_a.x[5] == 1 and vm_a.x[10] == 0
    assert vm_a.get(slots.STATE) == 5 and vm_a.get(slots.STATE + 8) == 2
    assert vm_a.get(LOG) == 1 and vm_a.get(LOG + 8) == 2 * (fail_p >> 9)
    sig_a = vm_a.get(80, 2752)

    # Run B (clean cross-key + cross-message s.Fits) and cloned Run D (F2 counterexample: owner tag-4 in freeP)
    vm_b = slots.Image(sign_src)
    vm_b.ops = words
    vm_b.x[2] = slots.ROM
    vm_b.put(0, sk2, 32)
    vm_b.put(48, msg2, 32)
    hi_f, hi_t = sk2 >> 128, sk1 >> 128
    remapped = {1: 0, 231: 0}
    owner_offer_pc = 0x2130
    assert words[(owner_offer_pc - 0x1000) // 4] == 0x73

    def remap_fits(q: int) -> int:
        tag = q & 255
        if tag == 1 and ((q >> 128) & ((1 << 128) - 1)) == hi_f:
            remapped[1] += 1
            return (q & ~(((1 << 128) - 1) << 128)) | (hi_t << 128)
        if tag == 231 and ((q >> 72) & 63) == 36 and ((q >> 90) & 63) == 45 and (q >> 383) == hi_f:
            remapped[231] += 1
            return (q & ((1 << 383) - 1)) | (hi_t << 383)
        return q

    def oracle_b(q: int) -> int:
        tag = q & 255
        if tag == 2:
            return win_salt + (179 << 203)
        if tag == 3:
            assert (q >> 192) == msg2 and ((q >> 64) & ((1 << 128) - 1)) == win_salt
            return win_digest
        return visit.table(remap_fits(q))

    # Run B up to the owner tag-4 offer ECALL (0x2130), clone VM for F2 counterexample Run D, then finish both
    mid_b = vm_b.run(0x1000, (owner_offer_pc, *halt_stops), reply=oracle_b, limit=700000000)
    assert mid_b == owner_offer_pc
    vm_d = visit.clone(vm_b)

    vm_b.run(owner_offer_pc, owner_offer_pc + 4, reply=oracle_b)
    stop_b = vm_b.run(owner_offer_pc + 4, halt_stops, reply=oracle_b, limit=10000000)
    assert stop_b == stop_a and vm_b.x[5] == 1 and vm_b.x[10] == 0
    assert vm_b.get(slots.STATE) == 1 and vm_b.get(slots.STATE + 8) == 1 and vm_b.get(LOG) == 0
    assert remapped == {1: 2632, 231: 2049}, remapped
    sig_b = vm_b.get(80, 2752)
    assert sig_a == sig_b

    # Finish Run D from 0x2130 with alternate valid freeP owner offer draw (DRAWS[0] - 1)
    used_alt = 0

    def oracle_d(q: int) -> int:
        nonlocal used_alt
        word = q & slots.MASK
        tag = word & 255
        if tag == 4 and ((word >> 8) & 3) == 0:
            used_alt += 1
            return visit.NX[0] * (visit.NODE % slots.CARRY[0]) + (visit.DRAWS[0] - 1)
        return visit.table(remap_fits(q))

    vm_d.run(owner_offer_pc, owner_offer_pc + 4, reply=oracle_d)
    stop_d = vm_d.run(owner_offer_pc + 4, halt_stops, reply=oracle_d, limit=10000000)
    assert stop_d == stop_a and vm_d.x[5] == 1 and vm_d.x[10] == 0 and used_alt == 1
    sig_d = vm_d.get(80, 2752)
    assert sig_d != sig_b

    # Verify all three signatures (sig_a on msg1, sig_b on msg2, sig_d on msg2) pass the reference verifier!
    class RefVerifier(Model):
        def __init__(self, m_int: int):
            super().__init__()
            self.m_int = m_int

        def ask(self, q: int) -> int:
            self.log.append(q)
            if (q & 255) == 3:
                assert ((q >> 64) & ((1 << 128) - 1)) == win_salt and (q >> 192) == self.m_int
                return win_digest
            return visit.table(q)

    for m_int, sig in ((msg1, sig_a), (msg2, sig_b), (msg2, sig_d)):
        v = RefVerifier(m_int)
        assert v.run(slots.little(m_int, 32), slots.little(sig, 2752), pk)
        assert len(v.log) == 2257

    sig_ab_sha = sha256(slots.little(sig_a, 2752)).hexdigest()[:16]
    sig_d_sha = sha256(slots.little(sig_d, 2752)).hexdigest()[:16]
    print(
        f"RV64_FITS_AGREE words=8006 triesA=5 paidA=2 logA=1 triesB=1 paidB=1 "
        f"remap1={remapped[1]} remap231={remapped[231]} sig_eq=True sig_sha16={sig_ab_sha}"
    )
    print(
        f"FALSIFY_CHECKS f1_ticket_ne_issue=True log_modes=2 "
        f"f2_free_tag4_sig_ne=True verifier_calls=2257 alt_sha16={sig_d_sha}"
    )


if __name__ == "__main__":
    main()
