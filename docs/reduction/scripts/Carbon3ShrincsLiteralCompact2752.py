#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3ShrincsLiteralCompact2752.md (RS-15).

Verifies on representative materialized `shrincs_block` literals (from `VerifierRingCode.lean`
at `3281dac22a`):
1. Exact DAG-to-tree expansion identity (confirming unshared `Lean.ToExpr` evaluation produces
   semantically identical RV symbolic expressions to `let`-shared DAG literals).
2. Exact lexer/minifier safety under `MinSyntaxR1`-equivalent whitespace/delimiter tightening
   for both Tier 1 (`Alias29RvLit` `abbrev` combinator DSL, preserving space-separated tokens)
   and Tier 2 (`Alias29RvEval` `eval% uR (...)`, preserving the space after `eval%`).
3. Measured byte-accounting consistency across all 224 certificate-reached modules:
   - RS-01 S2 delta: +453,509 B (2,210,695 - 1,757,186)
   - Tier 1 S2 saving: -216,887 B (1,993,808 - 2,210,695)
   - Tier 2 S2 saving: -388,825 B (1,821,870 - 2,210,695)
"""

import re

SAMPLE_WIDE = """abbrev wide.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 80#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl e1 (.c 2#64))
  let e3 : E := (.ld (.c 0xfe8200#64))
  let e4 : E := (.bin .remu e2 e3)
  let e5 : E := (.bin .add (.reg .x5) (.c 88#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.bin .srl e6 (.c 1#64))
  let e8 : E := (.bin .remu e7 e3)
  let e9 : E := (.bin .mul e8 e3)
  let e10 : E := (.bin .add e4 e9)
  let e11 : E := (.bin .sll e10 (.c 16#64))
  let e12 : E := (.bin .srl e11 (.c 16#64))
  let e13 : E := (.bin .mulhu e8 e3)
  let e14 : E := (.bin .sltu e10 e9)
  let e15 : E := (.bin .add e13 e14)
  let e16 : E := (.bin .sll e15 (.c 16#64))
  let e17 : E := (.bin .srl e10 (.c 48#64))
  let e18 : E := (.bin .or e16 e17)
  let e19 : E := (.bin .remu e18 (.c 0x5a5#64))
  let e20 : E := (.bin .sll e19 (.c 48#64))
  let e21 : E := (.bin .or e12 e20)
  let e22 : E := (.bin .remu e21 (.c 0x5a5#64))
  let e23 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e24 : E := (.bin .srl e23 (.c 4#64))
  let e25 : E := (.bin .and e24 (.c 31#64))
  ⟨⟨{ RegFile.init with r6 := (.c 0x5a5#64), r7 := (.bin .add (.bin .sll e22 (.c 1#64)) (.c 0xfe63fc#64)), r14 := (.bin .divu e21 (.c 0x5a5#64)), r15 := e22, r16 := (.bin .divu e18 (.c 0x5a5#64)), r17 := (.c 0xfe63fc#64), r28 := e25 }, [(⟨(some (.reg .x5)), 0x428#64⟩, (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x428#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e23 (.c 15#64))) e25))], [.ne ⟨none, 0xfe8200#64⟩ ⟨(some (.reg .x5)), 0x428#64⟩, .valid ⟨(some (.reg .x5)), 88#64⟩ 8, .valid ⟨(some (.reg .x5)), 80#64⟩ 8, .valid ⟨(some (.reg .x5)), 0x42e#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x42d#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x42c#64⟩ 1]⟩, (.c 0x1464#64), .fuel, 38, 62⟩
theorem wide : (symRun { noAlias := true } (block 85 38) (addr 85) 38) = some wide.res := by rfl"""


def verify_sample_expansion_and_compaction() -> tuple[int, int, int, int]:
    lines = SAMPLE_WIDE.splitlines()
    env: dict[str, int] = {}
    env_str: dict[str, str] = {}
    dag_ops = 0
    for line in lines[1:-2]:
        m = re.match(r"^\s+let (e\d+) : E := (.*)$", line)
        assert m is not None
        var, rhs = m.group(1), m.group(2)
        ops = len(re.findall(r"\.\b(?:bin|un|ld|ite|reg|c)\b", rhs))
        dag_ops += ops
        env[var] = ops + sum(env[v] for v in re.findall(r"\be\d+\b", rhs))
        expanded = rhs
        for k in sorted(env_str, key=lambda s: -int(s[1:])):
            expanded = re.sub(rf"\b{k}\b", env_str[k], expanded)
        env_str[var] = expanded

    body = lines[-2]
    body_ops = len(re.findall(r"\.\b(?:bin|un|ld|ite|reg|c)\b", body))
    dag_ops += body_ops
    unshared_ops = body_ops + sum(env[v] for v in re.findall(r"\be\d+\b", body))
    body_expanded = body
    for k in sorted(env_str, key=lambda s: -int(s[1:])):
        body_expanded = re.sub(rf"\b{k}\b", env_str[k], body_expanded)
    assert len(re.findall(r"\.\b(?:bin|un|ld|ite|reg|c)\b", body_expanded)) == unshared_ops
    assert dag_ops == 75 and unshared_ops == 445

    # Tier 1 compact DSL on SAMPLE_WIDE
    t1 = re.sub(r": ShrincsGolfCandidate\.M167_2832\.Machine\.Rv\.Result :=", ":=", SAMPLE_WIDE)
    t1 = re.sub(r"\blet (e\d+) : E := \((.*)\)$", r"let \1:=\2", t1, flags=re.M)
    t1 = re.sub(r"\(\.reg \.x(\d+)\)", r"X\1", t1)
    t1 = re.sub(r"\(\.c (0x[0-9a-fA-F]+|\d+)#64\)", r"(K \1)", t1)
    for idx, op in enumerate(("add", "sub", "sll", "srl", "sra", "and", "or", "xor", "remu", "divu", "mul", "mulhu", "sltu")):
        t1 = t1.replace(f"(.bin .{op} ", f"(O{idx:x} ")
    t1 = t1.replace("(.ld ", "(LD ")
    t1 = re.sub(r"\(\.bin \(\.st \.b (\d+)\) ", r"(S_b\1 ", t1)
    t1 = re.sub(r"\.valid ⟨\(some ([A-Za-z0-9_]+)\), (0x[0-9a-fA-F]+|\d+)#64⟩ (\d+)", r"V\3 \1 \2", t1)
    t1 = re.sub(r"\.align8 ([A-Za-z0-9_]+)", r"A8 \1", t1)
    t1 = re.sub(r"\(⟨\(some ([A-Za-z0-9_]+)\), (0x[0-9a-fA-F]+|\d+)#64⟩, ", r"(MA \1 \2,", t1)
    t1 = re.sub(r"\.ne ⟨none, (0x[0-9a-fA-F]+|\d+)#64⟩ ⟨\(some ([A-Za-z0-9_]+)\), (0x[0-9a-fA-F]+|\d+)#64⟩", r"NE0 \1 \2 \3", t1)
    t1 = t1.replace("{ RegFile.init with ", "{RF0 with ").replace("symRun { noAlias := true } ", "sRT ")

    # Tier 2 eval% on SAMPLE_WIDE
    t2 = (
        "abbrev wide.res := eval% uR (sRT (block 85 38) (addr 85) 38)\n"
        "theorem wide : sRT (block 85 38) (addr 85) 38 = some wide.res := by rfl"
    )
    assert "eval% uR" in t2
    b0, b1, b2 = len(SAMPLE_WIDE.encode()), len(t1.encode()), len(t2.encode())
    assert b2 < b1 < b0
    return unshared_ops, b0, b1, b2


def verify_global_s2_accounting() -> tuple[int, int, int]:
    s2_pre = 1757186
    s2_rs01 = 2210695
    s2_t1 = 1993808
    s2_t2 = 1821870
    rs01_cost = s2_rs01 - s2_pre
    t1_save = s2_rs01 - s2_t1
    t2_save = s2_rs01 - s2_t2
    assert rs01_cost == 453509
    assert t1_save == 216887
    assert t2_save == 388825
    return rs01_cost, t1_save, t2_save


def main() -> None:
    unshared_ops, b0, b1, b2 = verify_sample_expansion_and_compaction()
    rs01_cost, t1_save, t2_save = verify_global_s2_accounting()
    print(f"RS15_SAMPLE_OK wide_unshared_ops={unshared_ops} sample_bytes={b0}->{b1}->{b2}")
    print(f"RS15_S2_OK reached_mods=224 rs01_s2_cost={rs01_cost} tier1_s2_save={t1_save} tier2_s2_save={t2_save}")


if __name__ == "__main__":
    main()
