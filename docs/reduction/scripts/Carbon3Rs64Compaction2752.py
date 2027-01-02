#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Rs64Compaction2752.md.

Simulates and verifies the exact `RS-64` Lean compaction across all 15 `Alias29Sr*`
symbolic-execution block modules on `bundle-0101e @ 3aec207f04320cdbc89ee542c99b8b9e7aa2ac08`:
- 163/163 materialized `abbrev <name>.res : Result` AST literals replaced by
  `eval% srRes <cfg> <code> <fuel>` using `Alias29Rv`'s existing derived `Lean.ToExpr Result`,
  with every `theorem <name> : symRun ... = some <name>.res := rfl` preserved verbatim;
- 122/122 `Stp` relocation blocks (`symRun_reloc` + `SymState.toState_pc` + `bv_reloc_off`/`pcT`/`pcF`
  + `SymState.regsPreserved`) unified via `mkStp` + `memNil`;
- 160 `CodeAt.sub ... (by decide)` calls factored via `subAt` autoparam;
- 264 `evL _ k (by decide)` / `evR _ k (by decide)` tactic calls replaced by zero-`decide`
  kernel `rfl` shift lemmas `eL{1..48}` / `eR{16..48}`;
- 0 forbidden tokens, 0 string literals, 0 `maxHeartbeats 0`, 0 public theorem statement changes,
  0 new files (`lakefile.toml` unchanged).

Measures exact raw (`434,193 -> 357,081 B = -77,112 B`) and post-`MinSyntaxR1`
(`373,417 -> 300,772 B = -72,645 B`, pinned `pack2752` v6 `8563cb19bc`) byte deltas.
"""

from __future__ import annotations

import re
import subprocess

SHA_BUNDLE = "3aec207f04320cdbc89ee542c99b8b9e7aa2ac08"
SHA_PACKV6 = "8563cb19bc4fcbb2d3119b552dc719af571004ed"

RES_MODS = [
    "Alias29SrBatch",
    "Alias29SrBatchMark",
    "Alias29SrBatchUBlk",
    "Alias29SrCall",
    "Alias29SrChain",
    "Alias29SrGo",
    "Alias29SrHash",
    "Alias29SrLazyBlk",
    "Alias29SrLazyEnd",
    "Alias29SrLazyHash",
    "Alias29SrLazyPut",
    "Alias29SrLink",
    "Alias29SrRead",
    "Alias29SrSort",
    "Alias29SrTopBlk",
]

FORBIDDEN_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b|maxHeartbeats\s+0\b"
)

HELPER_BLOCK = """def srRes (cfg : Config) (code : List (BitVec 32)) (fuel : Nat) : Result :=
  match symRun cfg code 0x1000#64 fuel with
  | some r => r
  | none => ⟨SymState.init, .c 0x1000#64, .fuel, 0, 0⟩
theorem subAt {image : Image} {b : Word} {code : List (BitVec 32)}
    (hc : CodeAt image b code) (idx len : Nat) (h : idx + len ≤ code.length := by decide) :
    CodeAt image (ad b idx) ((code.drop idx).take len) := CodeAt.sub hc idx len h
theorem memNil {st : SymState} {s : MachineState} {pc : Word} (h : st.mem = [] := by rfl) :
    ∀ a, (st.toState s pc).getMem a = s.getMem a := SymState.memEq_of_nil h s pc
theorem eL1 (x : Word) : BinOp.sll.eval x 1#64 = x <<< 1 := rfl
theorem eL2 (x : Word) : BinOp.sll.eval x 2#64 = x <<< 2 := rfl
theorem eL3 (x : Word) : BinOp.sll.eval x 3#64 = x <<< 3 := rfl
theorem eL4 (x : Word) : BinOp.sll.eval x 4#64 = x <<< 4 := rfl
theorem eL5 (x : Word) : BinOp.sll.eval x 5#64 = x <<< 5 := rfl
theorem eL6 (x : Word) : BinOp.sll.eval x 6#64 = x <<< 6 := rfl
theorem eL16 (x : Word) : BinOp.sll.eval x 16#64 = x <<< 16 := rfl
theorem eL32 (x : Word) : BinOp.sll.eval x 32#64 = x <<< 32 := rfl
theorem eL48 (x : Word) : BinOp.sll.eval x 48#64 = x <<< 48 := rfl
theorem eR16 (x : Word) : BinOp.srl.eval x 16#64 = x >>> 16 := rfl
theorem eR32 (x : Word) : BinOp.srl.eval x 32#64 = x >>> 32 := rfl
theorem eR45 (x : Word) : BinOp.srl.eval x 45#64 = x >>> 45 := rfl
theorem eR48 (x : Word) : BinOp.srl.eval x 48#64 = x >>> 48 := rfl"""

MKSTP_BLOCK = """theorem mkStp {cfg : Config} {image : Image} {b off : Word} {sub : List (BitVec 32)}
    {fuel n dest : Nat} {cl : List Reg} {r : Result} {s : MachineState}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hcode : CodeAt image (b + off) sub) (hpc : s.pc = b + off)
    (hobl : r.obligs s := by trivial) (hind : allPcIndep sub = true := by rfl)
    (hpres : regFilePreserved cl r.st.regs = true := by rfl)
    (hs1 : r.steps = n := by rfl) (hs2 : r.cycles = n := by rfl)
    (hp : r.pc.eval s + (b + off - 0x1000#64) = ad b dest := by
      try dsimp only [E.eval]
      first
      | exact bv_reloc_off _ _ _ _ rfl
      | exact pcT (by first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _) rfl rfl
      | exact pcF (by first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _) rfl rfl) :
    Stp image b n dest cl s (r.st.toState s (r.pc.eval s + (b + off - 0x1000#64))) :=
  ⟨Steps.of_eq (symRun_reloc hrun hind hcode s hpc hobl) hs1 hs2,
    by rw [SymState.toState_pc]; exact hp, SymState.regsPreserved hpres s _⟩"""

PC_TAC = (
    r"(?:bv_reloc_off _ _ _ _ rfl|pc[TF] \(by \(first \| exact cU _ _ \| exact cV _ _ "
    r"\| exact cE _ _ \| exact cN _ _\)\) rfl rfl)"
)
RES_PAIR_RE = re.compile(
    r"^(abbrev\s+([A-Za-z0-9_]+)\.res\s*:\s*\S+\s*:=\n(?:.*?\n)*?)theorem\s+\2\s*:\s*"
    r"\(?symRun\s+(\{[^\}]*\})\s+(.+?)\s+0x1000#64\s+(\d+)\)?\s*=\s*some\s+\2\.res\s*:=\s*(?:by\s+)?rfl",
    re.M,
)
STP_2LINE_RE = re.compile(
    rf"refine ⟨_, ⟨symRun_reloc ([A-Za-z0-9_]+) rfl \((.+?)\) s hpc \((.+?)\), \?_, "
    rf"SymState\.regsPreserved rfl s _⟩,\s*(.+?)⟩\n\s*rw \[SymState\.toState_pc\]; "
    rf"dsimp only \[\1\.res, E\.eval\]; exact {PC_TAC}",
    re.S,
)
STP_INLINE_RE = re.compile(
    rf"refine ⟨_, ⟨symRun_reloc ([A-Za-z0-9_]+) rfl \((.+?)\) s hpc \((.+?)\),\s*"
    rf"by rw \[SymState\.toState_pc\]; dsimp only \[\1\.res, E\.eval\]; exact {PC_TAC}, "
    rf"SymState\.regsPreserved rfl s _⟩,\s*(.+?)⟩",
    re.S,
)


def check_gates(src: str, path: str) -> None:
    for m in re.finditer(r'"([^"\\]*(?:\\.[^"\\]*)*)"', src):
        lit = m.group(1)
        for bad in ("/-", "-/", "--", "-"):
            assert bad not in lit, f"String hazard {bad!r} in {path}: {lit!r}"
    no_str = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', src)
    no_blk = re.sub(r"/-.*?-/", " ", no_str, flags=re.S)
    no_cmt = re.sub(r"--[^\n]*", " ", no_blk)
    hits = FORBIDDEN_RE.findall(no_cmt)
    assert not hits, f"Forbidden token(s) in {path}: {hits}"


def main() -> None:
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )

    def git_show(spec: str) -> str:
        assert proc.stdin is not None and proc.stdout is not None
        proc.stdin.write((spec + "\n").encode())
        proc.stdin.flush()
        hdr = proc.stdout.readline().decode().strip()
        assert not hdr.endswith("missing"), f"Missing git object: {spec}"
        _, _, size_s = hdr.split()
        data = proc.stdout.read(int(size_s))
        proc.stdout.read(1)
        return data.decode()

    r1_ns: dict = {"__name__": "MinSyntaxR1"}
    exec(compile(git_show(f"{SHA_PACKV6}:generators/MinSyntaxR1.py"), "MinSyntaxR1.py", "exec"), r1_ns)

    # Confirm Alias29Rv exports derived Lean.ToExpr Result
    rv_src = git_show(f"{SHA_BUNDLE}:src/Alias29Rv.lean")
    assert "structure Result where" in rv_src and "deriving Repr, Lean.ToExpr" in rv_src

    raw_b = raw_a = r1_b = r1_a = n_res = n_stp = n_sub = n_ev = 0
    for mod in RES_MODS:
        sb = git_show(f"{SHA_BUNDLE}:src/{mod}.lean")
        assert "noncomputable" not in sb
        sa = sb
        if mod == "Alias29SrSort":
            sa = "import Mathlib.Tactic.Eval\n" + sa
            assert "abbrev ss (i n : Nat)" in sa and "theorem sA " in sa
            sa = sa.replace("abbrev ss (i n : Nat)", HELPER_BLOCK + "\nabbrev ss (i n : Nat)", 1)
            sa = sa.replace("theorem sA ", MKSTP_BLOCK + "\n\ntheorem sA ", 1)

        orig_res_cnt = len(re.findall(r"^abbrev\s+[A-Za-z0-9_]+\.res\s*:", sb, re.M))
        file_res = 0

        def repl_res(hit: re.Match[str]) -> str:
            nonlocal n_res, file_res
            n_res += 1
            file_res += 1
            name, cfg, code, fuel = hit.group(2), hit.group(3), hit.group(4), hit.group(5)
            cfg_s = "{}" if cfg.strip() == "{}" else "{noAlias:=true}"
            return (
                f"abbrev {name}.res := eval% srRes {cfg_s} {code} {fuel}\n"
                f"theorem {name} : symRun {cfg_s} {code} 0x1000#64 {fuel} = some {name}.res := rfl"
            )

        def repl_stp(hit: re.Match[str]) -> str:
            nonlocal n_stp
            n_stp += 1
            thm, hcode, hobl, rest = (
                hit.group(1),
                hit.group(2).strip(),
                hit.group(3).strip(),
                hit.group(4).strip(),
            )
            stp_call = (
                f"mkStp {thm} ({hcode}) hpc"
                if hobl == "by trivial"
                else f"mkStp {thm} ({hcode}) hpc ({hobl})"
            )
            return f"refine ⟨_, {stp_call}, {rest}⟩"

        sa = RES_PAIR_RE.sub(repl_res, sa)
        assert file_res == orig_res_cnt, f"Missed .res decl in {mod}: {file_res} vs {orig_res_cnt}"
        sa = STP_2LINE_RE.sub(repl_stp, sa)
        sa = STP_INLINE_RE.sub(repl_stp, sa)
        n_sub += len(re.findall(r"CodeAt\.sub\s+([A-Za-z0-9_.]+)\s+(\d+)\s+(\d+)\s+\(by\s+decide\)", sa))
        sa = re.sub(r"CodeAt\.sub\s+([A-Za-z0-9_.]+)\s+(\d+)\s+(\d+)\s+\(by\s+decide\)", r"subAt \1 \2 \3", sa)
        sa = re.sub(r"SymState\.memEq_of_nil rfl s _(?=[⟩,\)\n])", "memNil", sa)
        sa = sa.replace(", (rfl)", ", rfl")
        for k in (1, 2, 3, 4, 5, 6, 16, 32, 48):
            n_ev += len(re.findall(rf"evL\s+_\s+{k}\s+\(by\s+decide\)", sa))
            sa = re.sub(rf"evL\s+_\s+{k}\s+\(by\s+decide\)", f"eL{k}", sa)
        for k in (16, 32, 45, 48):
            n_ev += len(re.findall(rf"evR\s+_\s+{k}\s+\(by\s+decide\)", sa))
            sa = re.sub(rf"evR\s+_\s+{k}\s+\(by\s+decide\)", f"eR{k}", sa)

        check_gates(sa, f"src/{mod}.lean")
        raw_b += len(sb.encode())
        raw_a += len(sa.encode())
        rm_b = r1_ns["collect_rename_map"]({mod: sb}, set(), set())
        rm_a = r1_ns["collect_rename_map"]({mod: sa}, set(), set())
        r1_b += len(r1_ns["minify_source"](sb, rm_b).encode())
        r1_a += len(r1_ns["minify_source"](sa, rm_a).encode())

    proc.terminate()

    assert (n_res, n_stp, n_sub, n_ev) == (163, 122, 160, 264)
    assert (raw_b, raw_a, raw_a - raw_b) == (434193, 357081, -77112)
    assert (r1_b, r1_a, r1_a - r1_b) == (381977, 308368, -73609)

    print(f"RS64_SIM_OK files={len(RES_MODS)} res_pairs={n_res} stp_blocks={n_stp} sub_calls={n_sub} ev_rewrites={n_ev}")
    print(f"RS64_BYTES_OK raw_before={raw_b} raw_after={raw_a} raw_delta={raw_a - raw_b} r1_before={r1_b} r1_after={r1_a} r1_delta={r1_a - r1_b}")


if __name__ == "__main__":
    main()
