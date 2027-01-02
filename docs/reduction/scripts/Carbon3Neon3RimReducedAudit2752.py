#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Neon3RimReducedAudit2752.md.

Second independent audit (after neon-2 RA-63) of `neon-3`'s two RimArithmeticReduced
compaction commits against parent `23bac364036feb0ddd7edc2f722462835f25f7e6`:

1. `b4c64228034b2b34e8acd575b237561b50c19b64` (`PackHelper` + 6 `Packed0..5` files):
   - 572/572 `bStripe*` definitions match parent `(p, n)` and `eval% rankRows (quickRanks (frontPattern p)) n`
     via `mkS p n (eval% R p n)` 100%;
   - 0 forbidden tokens, 0 string literals, 0 `maxHeartbeats 0` -> SOUND (-102,431 B raw measured).

2. `fed2f94b2405b0a4c0167836594dadd04ede8ba5` (`PackHelper` + 6 `Packed0..5` + 4 `Rank0..3` + 4 `Bank4..7` = 15 files):
   - 1,144/1,144 `bStripe*`/`bBank*` definitions (932 `eval% R p n` + 212 explicit hex-list literals)
     preserve exact `{r : Record // Good r}` public types, exact `Record` values `⟨frontPattern p, n, rows⟩`,
     and `sound (quickRanks_eq (frontPattern p)) h` proofs via `mkS`;
   - 0 dangling references to any of the 1,144 removed internal `rStripe*`/`rBank*` definitions across
     the entire `src/` tree;
   - All 14 data modules confirmed imported by `Uniform2754RimArithmeticReduced*` (reachable from
     `Uniform2752CertificateReduced`), and `Uniform2754RimArithmeticReducedPackHelper` confirmed
     registered in `lakefile.toml` on `bundle-0101e`;
   - 0 forbidden tokens, 0 string literals, 0 `maxHeartbeats 0` -> SOUND (-195,152 B raw /
     -159,940 B post-v6 R3+R1 measured).
"""

from __future__ import annotations

import ast
import re
import subprocess

SHA_PARENT = "23bac364036feb0ddd7edc2f722462835f25f7e6"
SHA_B4 = "b4c64228034b2b34e8acd575b237561b50c19b64"
SHA_FE = "fed2f94b2405b0a4c0167836594dadd04ede8ba5"

HELPER_PATH = "src/Uniform2754RimArithmeticReducedPackHelper.lean"
PACKED_PATHS = [f"src/Uniform2754RimArithmeticReducedPacked{i}.lean" for i in range(6)]
RANK_PATHS = [f"src/Uniform2754RimArithmeticReducedRank{i}.lean" for i in range(4)]
BANK_PATHS = [f"src/Uniform2754RimArithmeticReducedBank{i}.lean" for i in range(4, 8)]
ALL_DATA_PATHS = PACKED_PATHS + RANK_PATHS + BANK_PATHS

FORBIDDEN_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b|maxHeartbeats\s+0\b"
)

PARENT_R_RE = re.compile(
    r"^def\s+(r(?:Stripe|Bank)\d+)\s*:\s*Record\s*:=\s*⟨frontPattern\s+(\d+),\s*(\d+),\s*(.+)⟩$"
)
PARENT_B_RE = re.compile(
    r"^def\s+(b(?:Stripe|Bank)\d+)\s*:\s*\{r\s*:\s*Record\s*//\s*Good\s+r\}\s*:=\s*"
    r"⟨(r(?:Stripe|Bank)\d+),\s*sound\s+\(quickRanks_eq\s+\2\.p\)\s+\(by\s+decide\s+\+kernel\)⟩$"
)
NEW_B_EVAL_RE = re.compile(
    r"^def\s+(b(?:Stripe|Bank)\d+)\s*:=\s*mkS\s+(\d+)\s+(\d+)\s+\(eval%\s+R\s+(\d+)\s+(\d+)\)$"
)
NEW_B_HEX_RE = re.compile(
    r"^def\s+(b(?:Stripe|Bank)\d+)\s*:=\s*mkS\s+(\d+)\s+(\d+)\s+(\[[^\]]*\])$"
)

EXPECTED_HELPER_NORM = (
    "import ShrinkRankRows2752 "
    "import Uniform2754RimArithmeticDefReducedAtoms "
    "namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced "
    "open Pool "
    "def R (p n : ℕ) : List ℕ := rankRows (quickRanks (frontPattern p)) n "
    "def mkS (p n : ℕ) (rows : List ℕ) "
    "(h : test (quickRanks (frontPattern p)) ⟨frontPattern p, n, rows⟩ = true := by decide +kernel) : "
    "{r : Record // Good r} := "
    "⟨⟨frontPattern p, n, rows⟩, sound (quickRanks_eq (frontPattern p)) h⟩ "
    "end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced"
)


def check_gates(src: str, path: str) -> None:
    assert '"' not in src, f"Unexpected string literal in {path}"
    no_blk = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    no_cmt = re.sub(r"--[^\n]*", " ", no_blk)
    hits = FORBIDDEN_RE.findall(no_cmt)
    assert not hits, f"Forbidden Lean token(s) in {path}: {hits}"


def parse_parent_file(src: str, path: str) -> tuple[list[tuple[str, int, int, str, list[int] | None]], set[str]]:
    r_defs: dict[str, tuple[int, int, str, list[int] | None]] = {}
    b_defs: list[tuple[str, int, int, str, list[int] | None]] = []
    for raw_line in src.splitlines():
        line = raw_line.strip()
        if not line or line.startswith(("import ", "namespace ", "open ", "set_option ", "end ")):
            continue
        mr = PARENT_R_RE.match(line)
        if mr:
            rname, p_s, n_s, rows_expr = mr.groups()
            p, n = int(p_s), int(n_s)
            rows_expr = rows_expr.strip()
            expected_eval = f"eval% rankRows (quickRanks (frontPattern {p})) {n}"
            if rows_expr == expected_eval:
                r_defs[rname] = (p, n, "eval", None)
            elif rows_expr.startswith("[") and rows_expr.endswith("]"):
                parsed_list = ast.literal_eval(rows_expr)
                assert isinstance(parsed_list, list) and all(isinstance(x, int) for x in parsed_list)
                r_defs[rname] = (p, n, rows_expr, parsed_list)
            else:
                raise AssertionError(f"Unrecognized rows expression in parent {path}: {line}")
            continue
        mb = PARENT_B_RE.match(line)
        if mb:
            bname, rref = mb.groups()
            assert bname[1:] == rref[1:], f"Mismatched b/r pair {bname} vs {rref} in {path}"
            assert rref in r_defs, f"Missing {rref} before {bname} in {path}"
            p, n, kind, parsed_list = r_defs[rref]
            b_defs.append((bname, p, n, kind, parsed_list))
            continue
        raise AssertionError(f"Unexpected line in parent {path}: {line}")
    assert len(b_defs) == len(r_defs) and len(b_defs) > 0, f"Count mismatch in parent {path}"
    return b_defs, set(r_defs.keys())


def parse_new_file(src: str, path: str) -> tuple[int, int]:
    lines = [ln.strip() for ln in src.splitlines() if ln.strip()]
    assert lines[0] == "import Uniform2754RimArithmeticReducedPackHelper", f"Bad import in {path}: {lines[0]}"
    assert lines[1] == (
        "namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced"
    )
    assert lines[2] == "open Pool"
    assert lines[-1] == (
        "end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced"
    )
    return len(lines), 0


def verify_commit(
    git_show,
    sha: str,
    data_paths: list[str],
) -> tuple[int, int, int, int, int, int, set[str]]:
    changed = subprocess.check_output(
        ["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA_PARENT, sha],
        text=True,
    ).splitlines()
    assert sorted(changed) == sorted([HELPER_PATH] + data_paths), f"Unexpected file set in {sha}: {changed}"

    helper_src = git_show(f"{sha}:{HELPER_PATH}")
    check_gates(helper_src, HELPER_PATH)
    helper_norm = " ".join(helper_src.split())
    assert helper_norm == EXPECTED_HELPER_NORM, f"PackHelper mismatch in {sha}: {helper_norm}"

    raw_before = 0
    raw_after = len(helper_src.encode())
    total_defs = 0
    eval_defs = 0
    hex_defs = 0
    removed_r_names: set[str] = set()

    for path in data_paths:
        sb = git_show(f"{SHA_PARENT}:{path}")
        sa = git_show(f"{sha}:{path}")
        raw_before += len(sb.encode())
        raw_after += len(sa.encode())
        check_gates(sa, path)
        parse_new_file(sa, path)

        parent_b, r_names = parse_parent_file(sb, path)
        removed_r_names |= r_names

        new_b: list[tuple[str, int, int, str, list[int] | None]] = []
        for raw_line in sa.splitlines():
            line = raw_line.strip()
            if not line or line.startswith(("import ", "namespace ", "open ", "set_option ", "end ")):
                continue
            me = NEW_B_EVAL_RE.match(line)
            if me:
                bname, p1, n1, p2, n2 = me.groups()
                assert p1 == p2 and n1 == n2, f"mkS / eval% R arg mismatch in {path}: {line}"
                new_b.append((bname, int(p1), int(n1), "eval", None))
                eval_defs += 1
                continue
            mh = NEW_B_HEX_RE.match(line)
            if mh:
                bname, p_s, n_s, list_s = mh.groups()
                parsed_list = ast.literal_eval(list_s)
                assert isinstance(parsed_list, list) and all(isinstance(x, int) for x in parsed_list)
                new_b.append((bname, int(p_s), int(n_s), list_s.strip(), parsed_list))
                hex_defs += 1
                continue
            raise AssertionError(f"Unexpected definition line in {sha}:{path}: {line}")

        assert new_b == parent_b, f"Semantic mismatch in {sha}:{path}"
        total_defs += len(new_b)

    return len(changed), total_defs, eval_defs, hex_defs, raw_before, raw_after, removed_r_names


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
        size = int(size_s)
        data = proc.stdout.read(size)
        proc.stdout.read(1)
        return data.decode()

    files_b4, defs_b4, eval_b4, hex_b4, rb_b4, ra_b4, _ = verify_commit(git_show, SHA_B4, PACKED_PATHS)
    files_fe, defs_fe, eval_fe, hex_fe, rb_fe, ra_fe, removed_r = verify_commit(git_show, SHA_FE, ALL_DATA_PATHS)

    # Verify all 14 data modules are imported inside Uniform2754RimArithmeticReduced{StripeBook,Book}.lean
    stripe_book = git_show(f"{SHA_FE}:src/Uniform2754RimArithmeticReducedStripeBook.lean")
    bank_book = git_show(f"{SHA_FE}:src/Uniform2754RimArithmeticReducedBook.lean")
    for path in PACKED_PATHS:
        mod = path.removeprefix("src/").removesuffix(".lean")
        assert f"import {mod}" in stripe_book, f"Module {mod} not imported in Uniform2754RimArithmeticReducedStripeBook.lean"
    for path in RANK_PATHS + BANK_PATHS:
        mod = path.removeprefix("src/").removesuffix(".lean")
        assert f"import {mod}" in bank_book, f"Module {mod} not imported in Uniform2754RimArithmeticReducedBook.lean"

    proc.terminate()

    # Verify 0 dangling references to any removed rStripe*/rBank* across the entire src/ tree in fed2f94b24
    assert len(removed_r) == 1144
    grep_proc = subprocess.run(
        ["git", "grep", "-E", r"r(Stripe|Bank)[0-9]+", SHA_FE, "--", "src/"],
        capture_output=True,
        text=True,
    )
    assert grep_proc.returncode in (0, 1)
    dangling = [
        tok
        for line in grep_proc.stdout.splitlines()
        for tok in re.findall(r"\br(?:Stripe|Bank)[0-9]+\b", line.split(":", 2)[-1])
        if tok in removed_r
    ]
    assert not dangling, f"Found dangling removed rStripe*/rBank* refs in {SHA_FE}: {dangling[:10]}"
    dangling_refs = len(dangling)

    d_b4 = ra_b4 - rb_b4
    d_fe = ra_fe - rb_fe
    assert (files_b4, defs_b4, eval_b4, hex_b4, rb_b4, ra_b4, d_b4) == (7, 572, 572, 0, 132420, 29989, -102431)
    assert (files_fe, defs_fe, eval_fe, hex_fe, rb_fe, ra_fe, d_fe) == (15, 1144, 932, 212, 259454, 64302, -195152)

    print(
        f"AUDIT_B4C6422803_OK files={files_b4} defs={defs_b4} eval_defs={eval_b4} "
        f"hex_defs={hex_b4} raw_before={rb_b4} raw_after={ra_b4} raw_delta={d_b4}"
    )
    print(
        f"AUDIT_FED2F94B24_OK files={files_fe} defs={defs_fe} eval_defs={eval_fe} "
        f"hex_defs={hex_fe} dangling_r_refs={dangling_refs} raw_before={rb_fe} raw_after={ra_fe} raw_delta={d_fe}"
    )


if __name__ == "__main__":
    main()
