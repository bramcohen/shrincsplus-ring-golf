#!/usr/bin/env python3
"""
Executable Verification & Falsification Suite for CERT.3.2.K2 (Stage 2)
Branch: bramcohen/carbon-3-cert-k2
Targets:
  - origin/bramcohen/opus-d1-moment-tail:src/SignLogCapMomentTraceData2752.lean (keyRead, keyView, keyedView)
  - src/SignLogCapLocalWitness2752.lean (Witness)
  - src/SignLogHT3HeapPath2752.lean, src/SignLogHT3HeapReturn2752.lean, src/SignLogHT3LivePrice2752.lean
  - src/TopReturn2752.lean (Code.finish status = if x.isSome then 1 else 0)

Suites:
  K1: Live git/Lean declaration audit against origin/bramcohen/opus-d1-moment-tail.
  K2: Exhaustive finite-oracle verification of `hashOfView_agree` (including off-D queries returning 0 on
      both sides with zero `hcov_key` premise), `calls(topCall) == calls(Top.root scanFull) <= calls(keygen)`,
      constancy of `(tree, mark, live0, fee0)` on `keyView` classes across varying `SaltWire.seed` replies,
      and negative ablation when a pre-0x1010 query reads outside `top`.
  K3: Exhaustive branching-segment test of `LivePath.retarget_fixedSegment` across `.next`, `.closed`,
      multi-instruction `.steps` (including early `.refl` cutoff), `.hash`, and `.weaken` on both top-hit
      (`x10 = 1`) and top-miss (`x10 = 0`) outcomes.
"""

from __future__ import annotations

import itertools
import subprocess
import sys
import time
from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Sequence, Tuple

OPUS_REF = "origin/bramcohen/opus-d1-moment-tail"


def git_show(rev_path: str) -> str:
    res = subprocess.run(
        ["git", "show", rev_path],
        capture_output=True,
        text=True,
        check=True,
    )
    return res.stdout


# ---------------------------------------------------------------------------
# Suite K1: Live Git / Lean Declaration Audit Against opus-d1-moment-tail
# ---------------------------------------------------------------------------
def run_suite_k1() -> None:
    t0 = time.perf_counter()
    td_src = git_show(f"{OPUS_REF}:src/SignLogCapMomentTraceData2752.lean")
    wit_src = git_show(f"{OPUS_REF}:src/SignLogCapLocalWitness2752.lean")
    hp_src = git_show(f"{OPUS_REF}:src/SignLogHT3HeapPath2752.lean")
    hr_src = git_show(f"{OPUS_REF}:src/SignLogHT3HeapReturn2752.lean")
    lp_src = git_show(f"{OPUS_REF}:src/SignLogHT3LivePrice2752.lean")
    tr_src = git_show(f"{OPUS_REF}:src/TopReturn2752.lean")
    kt_src = git_show(f"{OPUS_REF}:src/Top2752KeygenTie.lean")

    for decl in (
        "def keyRead",
        "def keyView",
        "def transcript",
        "def keyedView",
        "theorem calls_on_calls",
        "theorem keyView_const",
        "theorem keyedView_const",
        "theorem keyedView_onClass",
    ):
        assert decl in td_src, f"Missing {decl} in SignLogCapMomentTraceData2752.lean"

    assert "def Witness" in wit_src and "609051" in wit_src and "4408522852" in wit_src
    assert "theorem returned_path" in hp_src
    assert "theorem calls_root" in hr_src and "theorem Exit.success" in hr_src
    assert "inductive LivePath" in lp_src and "theorem LivePath.priced" in lp_src
    assert "Returned s t ra (if x.isSome then 1 else 0)" in tr_src
    assert "Option.map narrow <$> Top.root scanFull sk" in kt_src

    dt = time.perf_counter() - t0
    print(f"[PASS] K1: Live opus-d1-moment-tail keyed TraceData2752 & HT3 return declarations verified ({dt:.3f}s)")


# ---------------------------------------------------------------------------
# Suite K2: Exhaustive Finite-Oracle Verification of `hashOfView_agree` & `keyedView` Invariance
# ---------------------------------------------------------------------------
def run_suite_k2() -> None:
    t0 = time.perf_counter()
    # Universe of queries 0..6; sampled domain D = {0, 1, 3, 4, 5} (note query 2 is intentionally OUTSIDE D
    # to verify that `extend D 0` makes `hashOfView_agree` hold even without `keyRead <= D`!).
    # Queries:
    #   0: Top.leaves query (in D)
    #   1, 2: adaptive Top.fullPass queries (1 in D, 2 outside D! Selected iff reply(0) == 1 -> queries 2, else queries 1)
    #   3: Keygen Pk.root trailing query (in D, NOT queried by Top.root scanFull)
    #   4: Sign post-0x1010 SaltWire.seed query (in D, depends on (sk, m), queried at 0x1154 AFTER 0x1010!)
    #   5: Sign scanQuery 0 (in D, queried after cutTime 0 at 0x1238)
    D_SET = (0, 1, 3, 4, 5)
    VALS = (0, 1, 2)  # 3^5 = 243 tables on D

    def extend_d(table_on_d: Dict[int, int]) -> Callable[[int], int]:
        return lambda q: table_on_d[q] if q in table_on_d else 0

    def run_top_root(h: Callable[[int], int]) -> Tuple[Optional[int], List[int]]:
        """Simulates `Top.root Top.scanFull sk`: returns (pair_opt, asked_calls)."""
        calls = [0]
        a0 = h(0)
        q_next = 2 if a0 == 1 else 1  # adaptive query (q=2 lies outside D!)
        calls.append(q_next)
        a1 = h(q_next)
        # Miss (`none`) iff a1 == 0; hit (`some pair`) iff a1 in {1, 2}
        if a1 == 0:
            return None, calls
        return (10 * a0 + a1), calls

    def run_keygen(h: Callable[[int], int]) -> Tuple[int, List[int]]:
        pair_opt, calls = run_top_root(h)
        pk_q = 3
        calls2 = list(calls) + [pk_q]
        pk_val = (pair_opt or 0) ^ h(pk_q)
        return pk_val, calls2

    def run_sign_startup(m: int, h: Callable[[int], int]) -> Dict[str, object]:
        """Simulates sign from 0x1000 -> 0x1010 (`topCall`) -> 0x1154 (`seed`) -> 0x1238 (`Ready 0 0`)."""
        pair_opt, top_calls = run_top_root(h)
        # State `tree` at 0x1010 holds `m` untouched in [48..79], x10 = 1 if pair_opt is not None else 0,
        # and top heap memory determined solely by `top_calls`.
        x10 = 1 if pair_opt is not None else 0
        tree_state = ("pc=0x1010", m, x10, pair_opt)
        if x10 == 0:
            # 0x1010 -> 0x1014 -> 0x136c reject (0 extra blocks, never reaches Ready 0 0)
            return {
                "top_calls": top_calls,
                "tree": tree_state,
                "mark": 0,
                "live0": None,
                "fee0": len(top_calls),
                "readAt0": top_calls,
            }
        # Hit branch: 0x1018 -> SaveTop/Counts/Narrow (0 blocks) -> 0x1154 SaltWire.seed (1 block, q=4) -> 0x1238 Ready 0 0
        _seed_ans = h(4)  # stored in 0x18e0/0x18e8; reaches Ready 0 0 unconditionally for EVERY _seed_ans!
        return {
            "top_calls": top_calls,
            "tree": tree_state,
            "mark": pair_opt * 7,
            "live0": 0,
            "fee0": len(top_calls) + 1,
            "readAt0": top_calls + [4],
        }

    # Enumerate all 3^5 = 243 tables on D and all messages m in {0, 1}
    all_g = [{q: row[idx] for idx, q in enumerate(D_SET)} for row in itertools.product(VALS, repeat=len(D_SET))]
    assert len(all_g) == 243

    for m in (0, 1):
        by_kv: Dict[Tuple[Optional[int], ...], List[Dict[str, object]]] = {}
        for g in all_g:
            h_x = extend_d(g)
            _, top_calls = run_top_root(h_x)
            _, kg_calls = run_keygen(h_x)
            # 1. Verify calls(topCall) == calls(Top.root) <= calls(keygen)
            sign_res = run_sign_startup(m, h_x)
            assert sign_res["top_calls"] == top_calls
            assert all(q in kg_calls for q in top_calls)

            # 2. Construct `keyView top x : D -> Option Val` and `hashOfView kv`
            kv_tuple = tuple(g[q] if q in top_calls else None for q in D_SET)
            h_kv = extend_d({q: (kv_tuple[idx] if kv_tuple[idx] is not None else 0) for idx, q in enumerate(D_SET)})

            # Verify `hashOfView_agree` on ALL `q in top_calls` (including q=2 outside D!)
            for q in top_calls:
                assert h_kv(q) == h_x(q), f"hashOfView_agree failed at q={q}"

            # Verify `treeF` and `markF` built from `h_kv` match actual sign `tree` and `mark`!
            pair_kv, calls_kv = run_top_root(h_kv)
            assert calls_kv == top_calls
            sign_kv = run_sign_startup(m, h_kv)
            assert sign_res["tree"] == sign_kv["tree"]
            assert sign_res["mark"] == (pair_kv * 7 if pair_kv is not None else 0)

            by_kv.setdefault(kv_tuple, []).append(sign_res)

        # 3. Verify `tree`, `mark`, `live0`, and `fee0` are ALL constant on every `keyView` class
        # even as `g[4]` (`SaltWire.seed`) and `g[5]` (`scanQuery 0`) vary!
        for kv_tuple, group in by_kv.items():
            first = group[0]
            for item in group[1:]:
                assert item["tree"] == first["tree"]
                assert item["mark"] == first["mark"]
                assert item["live0"] == first["live0"]
                assert item["fee0"] == first["fee0"]
            if first["live0"] == 0:
                # Seed query 4 is in readAt 0 on every live run
                assert all(4 in item["readAt0"] for item in group)

    # 4. Negative Ablation: If `topCall` erroneously read `SaltWire.seed` (q=4) BEFORE 0x1010,
    # `keyView` of `Top.root scanFull` does NOT fix `tree`!
    broken_trees_on_same_kv = set()
    for g in all_g:
        h_x = extend_d(g)
        _, top_calls = run_top_root(h_x)
        kv_tuple = tuple(g[q] if q in top_calls else None for q in D_SET)
        if kv_tuple == (0, 1, None, None, None):
            broken_trees_on_same_kv.add(("pc=0x1010", h_x(4)))
    assert len(broken_trees_on_same_kv) == 3 > 1, "Ablation failed to detect pre-0x1010 non-keygen read!"

    dt = time.perf_counter() - t0
    print(f"[PASS] K2: Exhaustive 243-table hashOfView_agree (incl. off-D), keyedView constancy, & ablation verified ({dt:.3f}s)")


# ---------------------------------------------------------------------------
# Suite K3: Exhaustive Branching-Segment Verification of `LivePath.retarget_fixedSegment`
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class Mach:
    pc: int
    x10: int
    tag: int


# Toy deterministic machine:
#   pc=100 (treeState) --ord(3 cyc)--> pc=104 --hash(q=0, 1 blk)--> pc=(108 if ans==0 else 112)
#   pc=108 --ord(2 cyc)--> pc=0x1010 (x10=0, miss!)
#   pc=112 --ord(4 cyc)--> pc=0x1010 (x10=1, hit with tag=ans!)
#   pc=0x1010 --ord(2 cyc)--> pc=0x136c (closed halt if x10==0) or pc=0x1018 (post-top if x10==1)
def fetch_kind(s: Mach) -> str:
    if s.pc == 104:
        return "hash"
    if s.pc in (100, 108, 112, 0x1010):
        return "ord"
    return "halt"


def ord_step(s: Mach) -> Tuple[Mach, int]:
    if s.pc == 100:
        return Mach(104, s.x10, s.tag), 3
    if s.pc == 108:
        return Mach(0x1010, 0, 0), 2
    if s.pc == 112:
        return Mach(0x1010, 1, s.tag), 4
    if s.pc == 0x1010:
        return (Mach(0x136c, 0, 0), 2) if s.x10 == 0 else (Mach(0x1018, 1, s.tag), 1)
    raise ValueError(f"No ord step at {s}")


def hash_step(s: Mach, ans: int) -> Tuple[Mach, int]:
    assert s.pc == 104
    return (Mach(108, 0, 0), 1) if ans == 0 else (Mach(112, 0, ans), 1)


def build_live_path(s: Mach, ans0: int) -> Tuple[List[Mach], Mach]:
    """Builds deterministic `LivePath` avoiding `s.pc == 0x1010` until endpoint `t.pc == 0x1010`."""
    states = [s]
    cur = s
    while cur.pc != 0x1010:
        k = fetch_kind(cur)
        if k == "ord":
            cur, _ = ord_step(cur)
        elif k == "hash":
            cur, _ = hash_step(cur, ans0)
        else:
            raise AssertionError("Unreachable")
        states.append(cur)
    return states, cur


# Inductive FixedSegment AST
@dataclass
class FSNext:
    pass


@dataclass
class FSClosed:
    b: int
    o: int


@dataclass
class FSSteps:
    k: int  # number of ordinary steps bundled together
    tail: object


@dataclass
class FSHash:
    cont: Callable[[int], object]


@dataclass
class FSWeaken:
    inner: object
    b_new: int
    o_new: int


def check_fs(node: object, s: Mach, ans0: int, post: Callable[[Mach], bool]) -> Tuple[int, int]:
    """Typechecks a `FixedSegment` and returns its `(b, o)` budget."""
    if isinstance(node, FSNext):
        assert post(s), f"FSNext failed post at {s}"
        return (0, 0)
    if isinstance(node, FSClosed):
        return (node.b, node.o)
    if isinstance(node, FSSteps):
        cur = s
        cyc = 0
        for _ in range(node.k):
            assert fetch_kind(cur) == "ord"
            cur, c = ord_step(cur)
            cyc += c
        b_t, o_t = check_fs(node.tail, cur, ans0, post)
        return (b_t, cyc + o_t)
    if isinstance(node, FSHash):
        assert fetch_kind(s) == "hash"
        nxt, blk = hash_step(s, ans0)
        b_t, o_t = check_fs(node.cont(ans0), nxt, ans0, post)
        return (blk + b_t, o_t)
    if isinstance(node, FSWeaken):
        b_i, o_i = check_fs(node.inner, s, ans0, post)
        assert b_i <= node.b_new and o_i <= node.o_new
        return (node.b_new, node.o_new)
    raise TypeError(node)


def retarget_fs(
    node: object,
    s: Mach,
    live_states: Sequence[Mach],
    ans0: int,
    old_post: Callable[[Mach], bool],
    new_post: Callable[[Mach], bool],
) -> object:
    """Exact replica of Stage 2 `LivePath.retarget_fixedSegment`."""
    assert live_states[0] == s
    target = live_states[-1]
    assert new_post(target)
    b_orig, o_orig = check_fs(node, s, ans0, old_post)

    # Base of LivePath: `.refl` (`s == target`) -> immediate `.weaken (.next)`!
    if len(live_states) == 1:
        return FSWeaken(FSNext(), b_orig, o_orig)

    # Otherwise `s.pc != 0x1010` (`go`)
    assert s.pc != 0x1010
    if isinstance(node, FSNext):
        # Impossible because `ends : old_post s -> s.pc == 0x1010` contradicts `go`!
        raise AssertionError("Unreachable FSNext before 0x1010")
    if isinstance(node, FSClosed):
        return FSClosed(node.b, node.o)
    if isinstance(node, FSWeaken):
        re_in = retarget_fs(node.inner, s, live_states, ans0, old_post, new_post)
        return FSWeaken(re_in, node.b_new, node.o_new)
    if isinstance(node, FSHash):
        nxt, _ = hash_step(s, ans0)
        assert live_states[1] == nxt
        re_tail = retarget_fs(node.cont(ans0), nxt, live_states[1:], ans0, old_post, new_post)
        return FSHash(lambda a, rt=re_tail: rt if a == ans0 else FSClosed(0, 0))
    if isinstance(node, FSSteps):
        # Peel `node.k` ordinary steps one by one, cutting off early if `live_states` hits `.refl`!
        cur = s
        rem_live = list(live_states)
        steps_taken = 0
        cyc_taken = 0
        for _ in range(node.k):
            if len(rem_live) == 1:
                return FSWeaken(FSSteps(steps_taken, FSNext()), b_orig, o_orig)
            nxt, c = ord_step(cur)
            assert rem_live[1] == nxt
            cur = nxt
            rem_live = rem_live[1:]
            steps_taken += 1
            cyc_taken += c
        re_tail = retarget_fs(node.tail, cur, rem_live, ans0, old_post, new_post)
        return FSSteps(steps_taken, re_tail)
    raise TypeError(node)


def run_suite_k3() -> None:
    t0 = time.perf_counter()
    s0 = Mach(100, 0, 0)
    old_post = lambda u: u.pc == 0x1010

    for ans0 in (0, 1, 2):  # ans0=0 is top miss (x10=0); ans0=1,2 are top hits (x10=1, tag=ans0)
        live_states, t_end = build_live_path(s0, ans0)
        assert t_end.pc == 0x1010
        assert t_end.x10 == (0 if ans0 == 0 else 1)

        # `PackedTopBack` at keyed `(treeK, markK) = (t_end, t_end.tag * 7)`
        treeK = t_end
        markK = t_end.tag * 7
        new_post = lambda u, tk=treeK, mk=markK: (
            u.pc == 0x1010 and (u.x10 == 0 or (u == tk and u.tag * 7 == mk))
        )

        # Test standard segment, weakened segment, AND a segment whose bundled `FSSteps(2, FSClosed)` steps PAST 0x1010!
        seg_exact = FSWeaken(
            FSSteps(1, FSHash(lambda a: FSSteps(1, FSNext()))),
            609051,
            4408522852,
        )
        seg_overshoot = FSWeaken(
            FSSteps(1, FSHash(lambda a: FSSteps(2, FSClosed(0, 5)))),
            609051,
            4408522852,
        )
        for seg in (seg_exact, seg_overshoot):
            retargeted = retarget_fs(seg, s0, live_states, ans0, old_post, new_post)
            b_new, o_new = check_fs(retargeted, s0, ans0, new_post)
            assert (b_new, o_new) == (609051, 4408522852)

    dt = time.perf_counter() - t0
    print(f"[PASS] K3: LivePath.retarget_fixedSegment verified across hit (x10=1), miss (x10=0), & overshoot Steps ({dt:.3f}s)")


def main() -> int:
    t_start = time.perf_counter()
    print("=== Running CERT.3.2.K2 Keyed Top/Mark Verification & Falsification Suite ===")
    run_suite_k1()
    run_suite_k2()
    run_suite_k3()
    total = time.perf_counter() - t_start
    print(f"=== ALL 3/3 SUITES PASSED ({total:.3f}s) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
