#!/usr/bin/env python3
"""Standalone replay verifier for Carbon2Alias29CheckLoadAudit2752.md.

Independently audits:
1. `da35d985b9da0f160e28c00381eaf861ae6dd447` (`bramcohen/neon-2-rs-alias29check-i`,
   `Alias29SizeTest.lean` + 22 `Alias29Check{07..28}I.lean` files).
2. `2771a4bab0d02a3c6e66a1e5d2092f838e2bc1ec` (`bramcohen/neon-2-rs-load-sizes`,
   7 `Uniform2754Load{15..21}Sizes.lean` files).

Checks:
- Zero forbidden source-gate tokens (`macro`, `syntax`, `elab`, `native_decide`,
  `bv_decide`, `implemented_by`, `sorry`, `admit`, `axiom`), finite `maxHeartbeats`,
  and zero string-literal hyphens / comment delimiters across all modified files.
- Definitional equivalence of post-commit `sizeAll` (`SZ`/`szOf` and `E`/`eOf`) to
  pre-commit `sizeAll` across all 22 + 7 files.
- Reachability from `Uniform2752CertificateReduced` + `Images2752` and exact count of
  dangling downstream references to the deleted `size1u16`..`size10u64` theorems across
  reachable closure modules and full-library `src/*.lean` modules.
"""

from __future__ import annotations

import re
import subprocess
import sys

SHA_CHECK = "da35d985b9da0f160e28c00381eaf861ae6dd447"
SHA_LOAD = "2771a4bab0d02a3c6e66a1e5d2092f838e2bc1ec"

BANNED_KW_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b"
)
IMPORT_RE = re.compile(r"(?m)^[ \t]*import +([A-Za-z0-9_.']+)")
STR_RE = re.compile(r'"(?:\\.|[^"\\])*"')
HB_RE = re.compile(r"set_option\s+maxHeartbeats\s+(\d+)")

SIZE_NAMES = [
    *(f"size{k}u16" for k in range(1, 11)),
    "size10u32",
    "size10u64",
]

EXPECTED_WITNESSES = [
    *(("16", str(11 - k), str(k), f"C{k}", f"V{k}") for k in range(1, 11)),
    ("32", "1", "10", "W32.FH", "W32.GH"),
    ("64", "1", "10", "W64.FH", "W64.GH"),
]


def git_text(*args: str) -> str:
    return subprocess.check_output(["git", *args], text=True)


def check_hygiene(text: str, path: str) -> None:
    stripped = re.sub(r"--[^\n]*", "", text)
    stripped = re.sub(r"/-.*?-/", "", stripped, flags=re.S)
    m = BANNED_KW_RE.search(stripped)
    if m:
        raise AssertionError(f"{path}: banned token {m.group(0)}")
    for hb in HB_RE.findall(stripped):
        if int(hb) <= 0:
            raise AssertionError(f"{path}: non-positive maxHeartbeats {hb}")
    for lit in STR_RE.findall(stripped):
        if "-" in lit or "/-" in lit or "-/" in lit:
            raise AssertionError(f"{path}: hyphen or comment delimiter in string {lit}")


def module_closure(sha: str, roots: list[str]) -> set[str]:
    files = git_text("ls-tree", "-r", "--name-only", sha, "src").splitlines()
    mod_set = {
        f[len("src/"):-len(".lean")].replace("/", ".")
        for f in files
        if f.startswith("src/") and f.endswith(".lean")
    }
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None
    seen: set[str] = set()
    stack = [r for r in roots if r in mod_set]
    try:
        while stack:
            mod = stack.pop()
            if mod in seen:
                continue
            seen.add(mod)
            rel = "src/" + mod.replace(".", "/") + ".lean"
            proc.stdin.write(f"{sha}:{rel}\n".encode())
            proc.stdin.flush()
            hdr = proc.stdout.readline().decode().strip().split()
            size = int(hdr[2])
            body = proc.stdout.read(size).decode("utf-8", errors="replace")
            proc.stdout.read(1)  # trailing LF
            for imp in IMPORT_RE.findall(body):
                if imp in mod_set and imp not in seen:
                    stack.append(imp)
    finally:
        proc.stdin.close()
        proc.wait()
    return seen


def audit_alias29check() -> tuple[int, int, int, int, int, int]:
    changed = git_text("diff-tree", "--no-commit-id", "--name-only", "-r", SHA_CHECK).splitlines()
    expected_files = ["src/Alias29SizeTest.lean"] + [
        f"src/Alias29Check{q:02d}I.lean" for q in range(7, 29)
    ]
    assert sorted(changed) == sorted(expected_files), f"unexpected file list: {changed}"

    st_after = git_text("show", f"{SHA_CHECK}:src/Alias29SizeTest.lean")
    check_hygiene(st_after, "src/Alias29SizeTest.lean")
    assert (
        "abbrev SZ (u q j k : Nat) := shapeSafe q j (phase u q k) ∧ singleSafe q (uniform u q k)"
        in st_after
    )
    assert "theorem szOf {u q j k : Nat} {c v : Nat → Nat}" in st_after

    sizeall_ok = 0
    for q in range(7, 29):
        path = f"src/Alias29Check{q:02d}I.lean"
        before = git_text("show", f"{SHA_CHECK}~1:{path}")
        after = git_text("show", f"{SHA_CHECK}:{path}")
        check_hygiene(after, path)
        for nm in SIZE_NAMES:
            assert f"theorem {nm} :" in before
            assert f"theorem {nm}" not in after
        expected_type = " ∧ ".join(
            f"SZ {u} {q} {j} {k}" for (u, j, k, _, _) in EXPECTED_WITNESSES
        )
        expected_proof = (
            "⟨"
            + ", ".join(
                f"szOf {c} {v} (by decide +kernel)" for (_, _, _, c, v) in EXPECTED_WITNESSES
            )
            + "⟩"
        )
        assert f"theorem sizeAll : {expected_type} :=" in after, f"{path}: sizeAll type mismatch"
        assert expected_proof in after, f"{path}: sizeAll proof mismatch"
        sizeall_ok += 1

    reach = module_closure(SHA_CHECK, ["Uniform2752CertificateReduced", "Images2752"])
    for q in range(7, 29):
        assert f"Alias29Check{q:02d}I" in reach

    ref_re = re.compile(
        r"\bAlias29Check(0[7-9]|1[0-9]|2[0-8])\.(size(?:[1-9]u16|10u16|10u32|10u64))\b"
    )
    grep_out = git_text(
        "grep", "-n", "-E",
        r"Alias29Check(0[7-9]|1[0-9]|2[0-8])\.(size([1-9]u16|10u16|10u32|10u64))",
        SHA_CHECK, "--", "src/*.lean",
    ).splitlines()

    broken_total_mods: set[str] = set()
    broken_reach_mods: set[str] = set()
    broken_total_refs = 0
    broken_reach_refs = 0
    for line in grep_out:
        # Format: <sha>:src/<Mod>.lean:<lineno>:<text>
        _, rest = line.split(":", 1)
        rel_path, _, content = rest.split(":", 2)
        mod = rel_path[len("src/"):-len(".lean")].replace("/", ".")
        hits = len(ref_re.findall(content))
        if hits:
            broken_total_mods.add(mod)
            broken_total_refs += hits
            if mod in reach:
                broken_reach_mods.add(mod)
                broken_reach_refs += hits

    return (
        len(changed),
        sizeall_ok,
        len(broken_reach_mods),
        broken_reach_refs,
        len(broken_total_mods),
        broken_total_refs,
    )


def audit_loadsizes() -> tuple[int, int, int, int, int, int, int]:
    changed = git_text("diff-tree", "--no-commit-id", "--name-only", "-r", SHA_LOAD).splitlines()
    expected_files = [f"src/Uniform2754Load{q}Sizes.lean" for q in range(15, 22)]
    assert sorted(changed) == sorted(expected_files), f"unexpected file list: {changed}"

    sizeall_ok = 0
    for q in range(15, 22):
        path = f"src/Uniform2754Load{q}Sizes.lean"
        before = git_text("show", f"{SHA_LOAD}~1:{path}")
        after = git_text("show", f"{SHA_LOAD}:{path}")
        check_hygiene(after, path)
        assert (
            "private abbrev E (u q j k : Nat) := "
            "Short2755.Primary.RootGame.Alias29.Reentry.Early.safe q j (phase u q k) ∧ "
            "singleSafe q (uniform u q k)"
        ) in after
        assert "private theorem eOf {u q j k : Nat} {c v : Nat → Nat}" in after
        for nm in SIZE_NAMES:
            assert f"theorem {nm} :" in before
            assert f"theorem {nm}" not in after
        expected_type = " ∧ ".join(
            f"E {u} {q} {j} {k}" for (u, j, k, _, _) in EXPECTED_WITNESSES
        )
        expected_proof = (
            "⟨"
            + ", ".join(
                f"eOf {c} {v} (by decide +kernel)" for (_, _, _, c, v) in EXPECTED_WITNESSES
            )
            + "⟩"
        )
        assert f"theorem sizeAll : {expected_type} :=" in after, f"{path}: sizeAll type mismatch"
        assert expected_proof in after, f"{path}: sizeAll proof mismatch"
        sizeall_ok += 1

    reach = module_closure(SHA_LOAD, ["Uniform2752CertificateReduced", "Images2752"])
    reach_sizes = [q for q in range(15, 22) if f"Uniform2754Load{q}Sizes" in reach]
    assert reach_sizes == [15, 16, 17, 18, 19, 20, 21], f"unexpected reachable Load*Sizes: {reach_sizes}"

    ref_re = re.compile(
        r"\bLoad(1[5-9]|2[01])\.(size(?:[1-9]u16|10u16|10u32|10u64))\b"
    )
    grep_out = git_text(
        "grep", "-n", "-E",
        r"Load(1[5-9]|2[01])\.(size([1-9]u16|10u16|10u32|10u64))",
        SHA_LOAD, "--", "src/*.lean",
    ).splitlines()

    broken_total_mods: set[str] = set()
    broken_reach_mods: set[str] = set()
    broken_total_refs = 0
    broken_reach_refs = 0
    for line in grep_out:
        _, rest = line.split(":", 1)
        rel_path, _, content = rest.split(":", 2)
        mod = rel_path[len("src/"):-len(".lean")].replace("/", ".")
        hits = len(ref_re.findall(content))
        if hits:
            broken_total_mods.add(mod)
            broken_total_refs += hits
            if mod in reach:
                broken_reach_mods.add(mod)
                broken_reach_refs += hits

    return (
        len(changed),
        sizeall_ok,
        len(reach_sizes),
        len(broken_reach_mods),
        broken_reach_refs,
        len(broken_total_mods),
        broken_total_refs,
    )


def main() -> None:
    nf1, ok1, rmod1, rref1, tmod1, tref1 = audit_alias29check()
    nf2, ok2, rs2, rmod2, rref2, tmod2, tref2 = audit_loadsizes()
    assert (nf1, ok1, rmod1, rref1, tmod1, tref1) == (23, 22, 8, 264, 30, 528)
    assert (nf2, ok2, rs2, rmod2, rref2, tmod2, tref2) == (7, 7, 7, 6, 84, 6, 84)
    print(
        f"da35d985b9 NOT_SOUND files={nf1} sizeAll_ok={ok1} "
        f"broken_reachable_mods={rmod1} broken_reachable_refs={rref1} "
        f"broken_total_mods={tmod1} broken_total_refs={tref1}"
    )
    print(
        f"2771a4bab0 NOT_SOUND files={nf2} sizeAll_ok={ok2} reachable_sizes_mods={rs2} "
        f"broken_reachable_mods={rmod2} broken_reachable_refs={rref2} "
        f"broken_total_mods={tmod2} broken_total_refs={tref2}"
    )


if __name__ == "__main__":
    main()
