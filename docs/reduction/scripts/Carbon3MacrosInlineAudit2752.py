#!/usr/bin/env python3
"""Independent second audit of RL-37 (418f7b5929, RA-39):
all 14 inlined tactic macros across 44 files (f36b544acc..418f7b5929).
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "generators"))
import MinSyntaxR1 as r1  # noqa: E402

BASE = "f36b544acc"
TIP = "418f7b5929b034c371453631694f1837b43f1904"

NATW = (
    "simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, "
    "Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]"
)
OBLW = (
    f"(repeat' with_reducible apply And.intro; all_goals first | exact True.intro "
    f"| (apply accessValid_of_nat <;> {NATW} <;> omega) "
    f"| (intro h; have h' := congrArg BitVec.toNat h; {NATW} at h'; omega))"
)
MEMW = (
    f"(repeat first "
    f"| (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; {NATW}; (try omega); done)) "
    f"| (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; {NATW} at h'; omega)); "
    f"try rfl)"
)
SR_C = "(first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)"
LANE_NE = "(intro h; replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega)"
LANE_ACC = "(apply accessValid_of_nat <;> simp only [wadd, wof] <;> omega)"
RNG = "simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]"
UNCHANGED = (
    "(intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; "
    "rcases h with e|e|e|e|e|e|e|e|e <;> subst r <;> rfl)"
)

FORBIDDEN_RAW = re.compile(
    r"\b(sorry|admit|axiom|macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by)\b"
)
DECL_HDR = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\s+([^\s({:\[]+)"
)


def extract_decl_headers(src: str) -> list[tuple[str, str]]:
    headers: list[tuple[str, str]] = []
    lines = src.splitlines()
    i = 0
    while i < len(lines):
        m = DECL_HDR.match(lines[i])
        if m:
            buf = [lines[i]]
            while i + 1 < len(lines) and ":=" not in buf[-1] and not buf[-1].rstrip().endswith("where"):
                i += 1
                buf.append(lines[i])
            sig = "\n".join(buf)
            if ":=" in sig:
                sig = sig.split(":=", 1)[0].rstrip()
            headers.append((m.group(1), sig))
        i += 1
    return headers


def drop_macro_defs(src: str) -> tuple[str, int]:
    lines = src.splitlines()
    out: list[str] = []
    removed = 0
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        if s in (
            "/-- Split `∀ rng ∈ [..], ..` and let `omega` finish. -/",
            "/-- Two addresses differ; an 8-byte access is valid. -/",
            "/-- Evaluate the registers, checks and jumps of a block; addresses become sums of numbers. -/",
            "/-- Obligations of a block once the registers are rewritten: valid accesses and different addresses. -/",
            "/-- Read back from a list of stores. -/",
        ):
            i += 1
            if i < len(lines) and lines[i].strip() == "":
                i += 1
            continue
        if re.match(r"^(?:local\s+)?macro\s+\"", s):
            removed += 1
            i += 1
            while i < len(lines):
                ns = lines[i]
                if ns == "" or re.match(
                    r"^(?:theorem|private\s+theorem|lemma|def|abbrev|structure|shrincs_block|/--|macro|local\s+macro)\b",
                    ns,
                ):
                    break
                i += 1
            continue
        out.append(lines[i])
        i += 1
    return "\n".join(out), removed


def expand_calls(src: str, fname: str) -> tuple[str, int, int]:
    s, removed_defs = drop_macro_defs(src)
    calls = 0
    if fname == "src/Uniform2752TreeBlocksLower.lean":
        s = s.replace(
            "**Does the block macro cut a branch?** No: the macro `shrincs_block`",
            "**Does the block command cut a branch?** No: the command `shrincs_block`",
        )

    def sub_count(pattern: str, repl, text: str) -> str:
        nonlocal calls
        text2, n = re.subn(pattern, repl, text)
        calls += n
        return text2

    s = sub_count(
        r"\bpev\s*\[([^\]]*)\]",
        lambda m: (
            "simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, "
            "RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, "
            "Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, " + m.group(1) + "]"
        ),
        s,
    )
    s = sub_count(
        r"\bev\s+\[([^\]]*)\]",
        lambda m: (
            "simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, "
            "Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, "
            "BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, " + m.group(1) + "]"
        ),
        s,
    )
    s = sub_count(
        r"\brp\s+([A-Za-z0-9_.]+)",
        lambda m: (
            "simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, "
            "Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, "
            + m.group(1)
            + ", and_true, true_and]"
        ),
        s,
    )
    s = sub_count(
        r"\bsr_ev2\s+([A-Za-z0-9_.]+)",
        lambda m: (
            "(simp only [Result.obligs, SymState.toState_getMem, "
            + m.group(1)
            + ", Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, "
            "evL _ 16 (by decide), evL _ 32 (by decide), evL _ 6 (by decide), evL _ 5 (by decide), "
            "evL _ 3 (by decide), evL _ 1 (by decide), evR _ 32 (by decide), evR _ 48 (by decide), "
            "BitVec.add_zero] <;> try simp only [evLr])"
        ),
        s,
    )
    s = sub_count(
        r"\bsr_ev\s+([A-Za-z0-9_.]+)",
        lambda m: (
            "simp only [Result.obligs, SymState.toState_getMem, "
            + m.group(1)
            + ", Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, "
            "evL _ 48 (by decide), evL _ 32 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), "
            "evR _ 45 (by decide), evR _ 48 (by decide), hlA, riA, mwA, BitVec.add_zero]"
        ),
        s,
    )
    s = sub_count(
        r"\bnatw(\s+at\s+(?:[A-Za-z0-9_'⊢]+|\*))?",
        lambda m: NATW + (m.group(1) or ""),
        s,
    )
    if "Alias29PreWork" in fname:
        s = sub_count(r"\brng\b", RNG, s)
    if "SignPackSplit" in fname:
        s = sub_count(r"\bunchanged\b", UNCHANGED, s)
    s = sub_count(r"\bsr_c\b", SR_C, s)
    s = sub_count(r"\blane_ne\b", LANE_NE, s)
    s = sub_count(r"\blane_acc\b", LANE_ACC, s)
    s = sub_count(r"\boblw\b", OBLW, s)
    s = sub_count(r"\bmemw\b", MEMW, s)
    return s, removed_defs, calls


def norm_tokens(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def main() -> None:
    files = subprocess.check_output(
        ["git", "diff", "--name-only", f"{BASE}..{TIP}"], cwd=REPO, text=True
    ).splitlines()
    assert len(files) == 44, f"expected 44 files, got {len(files)}"

    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        cwd=REPO,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None

    def get_blob(spec: str) -> str:
        proc.stdin.write((spec + "\n").encode("utf-8"))
        proc.stdin.flush()
        hdr = proc.stdout.readline().decode("utf-8").strip().split()
        assert len(hdr) >= 3 and hdr[1] == "blob", f"missing blob {spec}: {hdr}"
        size = int(hdr[2])
        raw = proc.stdout.read(size)
        proc.stdout.read(1)
        return raw.decode("utf-8")

    raw_before = 0
    raw_after = 0
    s2_before = 0
    s2_after = 0
    total_defs_removed = 0
    total_calls_expanded = 0
    exact_matches = 0
    sig_diffs = 0
    forbidden_hits = 0

    for f in files:
        b = get_blob(f"{BASE}:{f}")
        a = get_blob(f"{TIP}:{f}")
        raw_before += len(b.encode("utf-8"))
        raw_after += len(a.encode("utf-8"))
        s2_before += len(r1.minify_source(b, {}).encode("utf-8"))
        s2_after += len(r1.minify_source(a, {}).encode("utf-8"))
        if extract_decl_headers(b) != extract_decl_headers(a):
            sig_diffs += 1
        hits = FORBIDDEN_RAW.findall(a)
        if hits:
            forbidden_hits += len(hits)
        sim, rdefs, rcalls = expand_calls(b, f)
        total_defs_removed += rdefs
        total_calls_expanded += rcalls
        if norm_tokens(sim) == norm_tokens(a):
            exact_matches += 1

    proc.stdin.close()
    proc.wait()

    residual_macros = subprocess.run(
        ["git", "grep", "-n", "-E", r"^\s*(local\s+|scoped\s+)?macro(_rules)?\b", TIP, "--", "src/"],
        cwd=REPO,
        capture_output=True,
        text=True,
    )
    residual_count = len(residual_macros.stdout.splitlines())

    assert total_defs_removed == 14, f"expected 14 removed macros, got {total_defs_removed}"
    assert exact_matches == 44, f"expected 44/44 exact matches, got {exact_matches}"
    assert sig_diffs == 0, f"expected 0 signature diffs, got {sig_diffs}"
    assert forbidden_hits == 0, f"expected 0 forbidden tokens, got {forbidden_hits}"
    assert residual_count == 0, f"expected 0 residual src/ macro defs, got {residual_count}"

    print(
        f"RA-39RL37Macros files={len(files)} defs_removed={total_defs_removed} "
        f"calls_expanded={total_calls_expanded} exact_token_eq={exact_matches} "
        f"sig_diffs={sig_diffs} forbidden_hits={forbidden_hits} residual_src_macros={residual_count}"
    )
    print(
        f"RA-39Bytes raw_before={raw_before} raw_after={raw_after} "
        f"raw_delta={raw_after - raw_before:+d} "
        f"s2_r1_before={s2_before} s2_r1_after={s2_after} "
        f"s2_r1_delta={s2_after - s2_before:+d}"
    )


if __name__ == "__main__":
    main()
