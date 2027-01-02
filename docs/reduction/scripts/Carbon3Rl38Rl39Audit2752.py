#!/usr/bin/env python3
"""Independent audit for refilled READY.md RA-49:
1. carbon-1's RL-39 (210540f5ab on bramcohen/carbon-1-rl39-mem-splits):
   18-module memory splits + kernel memoization for LatestWide,
   Uniform2752FinalPProductEventsV2, and Uniform2752FinalPProductFullLowShape{4,5}
   (+ lakefile.toml cleanup).
2. carbon-1's RL-38 (633a2fa093 on bramcohen/carbon-1-rl38-fastend-heartbeats):
   replacement of unlimited `set_option maxHeartbeats 0` with finite `4000000`
   across all 21 FastEndBookSlice00..19 & FastEndSparse9_2752 modules.
"""
from __future__ import annotations

import re
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
RL39 = "210540f5ab7a929a5e8096c3a1da7a17b0bdc46b"
RL38 = "633a2fa093648d8c11b51405272e5a9f479577c9"

FORBIDDEN_RAW = re.compile(
    r"\b(sorry|admit|axiom|macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by)\b"
)
DECL_RE = re.compile(
    r"^\s*(?:protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s({:\[]+)"
)


def pub_sigs(src: str) -> dict[str, str]:
    out: dict[str, str] = {}
    lines = src.splitlines()
    i = 0
    while i < len(lines):
        m = DECL_RE.match(lines[i])
        if m and not lines[i].lstrip().startswith("private "):
            buf = [lines[i]]
            while i + 1 < len(lines) and ":=" not in buf[-1] and not buf[-1].rstrip().endswith("where"):
                i += 1
                buf.append(lines[i])
            sig = " ".join(x.strip() for x in "\n".join(buf).split(":=", 1)[0].splitlines())
            out[m.group(2)] = sig
        i += 1
    return out


def main() -> None:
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
        if len(hdr) < 3 or hdr[1] != "blob":
            return ""
        size = int(hdr[2])
        raw = proc.stdout.read(size)
        proc.stdout.read(1)
        return raw.decode("utf-8")

    # ── 1. Audit RL-38 (633a2fa093): 21 FastEnd* files ──────────────────────────
    f38 = subprocess.check_output(
        ["git", "diff", "--name-only", f"{RL38}^", RL38], cwd=REPO, text=True
    ).splitlines()
    assert len(f38) == 21
    rl38_exact = 0
    rl38_raw_before = 0
    rl38_raw_after = 0
    for f in f38:
        b = get_blob(f"{RL38}^:{f}")
        a = get_blob(f"{RL38}:{f}")
        rl38_raw_before += len(b.encode("utf-8"))
        rl38_raw_after += len(a.encode("utf-8"))
        assert not FORBIDDEN_RAW.findall(a), f"forbidden token in RL-38 {f}"
        assert "maxHeartbeats 0" not in a, f"maxHeartbeats 0 remains in {f}"
        if b.replace("set_option maxHeartbeats 0", "set_option maxHeartbeats 4000000", 1) == a:
            rl38_exact += 1
    assert rl38_exact == 21

    # ── 2. Audit RL-39 (210540f5ab): 18 Lean modules + lakefile.toml ────────────
    f39 = subprocess.check_output(
        ["git", "diff", "--name-only", f"{RL39}^", RL39], cwd=REPO, text=True
    ).splitlines()
    assert len(f39) == 19
    lean_files = [f for f in f39 if f.endswith(".lean")]
    assert len(lean_files) == 18

    rl39_raw_before = 0
    rl39_raw_after = 0
    rl39_forbidden = 0
    rl39_unlimited_hb = 0
    for f in lean_files:
        b = get_blob(f"{RL39}^:{f}")
        a = get_blob(f"{RL39}:{f}")
        rl39_raw_before += len(b.encode("utf-8"))
        rl39_raw_after += len(a.encode("utf-8"))
        rl39_forbidden += len(FORBIDDEN_RAW.findall(a))
        if re.search(r"\bmaxHeartbeats\s+0\b", a):
            rl39_unlimited_hb += 1
    assert rl39_forbidden == 0 and rl39_unlimited_hb == 0

    groups = [
        (
            "LatestWide",
            ["src/LatestWide.lean"],
            [
                "src/LatestWide.lean",
                "src/LatestWideDefs.lean",
                "src/LatestWideSub0.lean",
                "src/LatestWideSub1.lean",
                "src/LatestWideSub2.lean",
            ],
        ),
        (
            "EventsV2",
            ["src/Uniform2752FinalPProductEventsV2.lean"],
            [
                "src/Uniform2752FinalPProductEventsV2.lean",
                "src/Uniform2752FinalPProductEventsV2Anti.lean",
                "src/Uniform2752FinalPProductEventsV2Fee.lean",
                "src/Uniform2752FinalPProductEventsV2Select.lean",
            ],
        ),
        (
            "FullLowShape4",
            ["src/Uniform2752FinalPProductFullLowShape4.lean"],
            [
                "src/Uniform2752FinalPProductFullLowShape4.lean",
                "src/Uniform2752FinalPProductFullLowShape4Part0.lean",
                "src/Uniform2752FinalPProductFullLowShape4Part1.lean",
                "src/Uniform2752FinalPProductFullLowShape4Part2.lean",
                "src/Uniform2752FinalPProductFullLowFast.lean",
            ],
        ),
        (
            "FullLowShape5",
            ["src/Uniform2752FinalPProductFullLowShape5.lean"],
            [
                "src/Uniform2752FinalPProductFullLowShape5.lean",
                "src/Uniform2752FinalPProductFullLowShape5Part0.lean",
                "src/Uniform2752FinalPProductFullLowShape5Part1.lean",
                "src/Uniform2752FinalPProductFullLowShape5Part2.lean",
                "src/Uniform2752FinalPProductFullLowFast.lean",
            ],
        ),
    ]

    preserved_total = 0
    dropped_total = 0
    changed_total = 0
    for _, old_fs, new_fs in groups:
        osigs: dict[str, str] = {}
        for f in old_fs:
            osigs.update(pub_sigs(get_blob(f"{RL39}^:{f}")))
        nsigs: dict[str, str] = {}
        for f in new_fs:
            nsigs.update(pub_sigs(get_blob(f"{RL39}:{f}")))
        dropped = set(osigs) - set(nsigs)
        changed = [k for k in osigs if k in nsigs and osigs[k] != nsigs[k]]
        dropped_total += len(dropped)
        changed_total += len(changed)
        preserved_total += len(osigs) - len(dropped) - len(changed)
        # Confirm root module re-imports every split child
        root_txt = get_blob(f"{RL39}:{old_fs[0]}")
        for child in new_fs[1:]:
            mod_name = Path(child).stem
            assert f"import {mod_name}" in root_txt, f"{old_fs[0]} missing import {mod_name}"

    assert preserved_total == 136 and dropped_total == 0 and changed_total == 0

    # Verify lakefile.toml adds all 14 new modules and removes 0 live src/*.lean files
    lf_b = set(re.findall(r'"([A-Za-z0-9_.]+)"', get_blob(f"{RL39}^:lakefile.toml")))
    lf_a = set(re.findall(r'"([A-Za-z0-9_.]+)"', get_blob(f"{RL39}:lakefile.toml")))
    removed = lf_b - lf_a
    added = lf_a - lf_b
    src_at_rl39 = {
        p[4:-5]
        for p in subprocess.check_output(
            ["git", "ls-tree", "--name-only", "-r", RL39, "--", "src/"], cwd=REPO, text=True
        ).splitlines()
        if p.startswith("src/") and p.endswith(".lean") and "/" not in p[4:]
    }
    live_removed = [m for m in removed if m in src_at_rl39]
    assert len(added) == 14 and len(live_removed) == 0

    proc.stdin.close()
    proc.wait()

    print(
        f"RA-49RL38 files={len(f38)} exact_hb_edits={rl38_exact} "
        f"raw_delta={rl38_raw_after - rl38_raw_before:+d} forbidden_hits=0"
    )
    print(
        f"RA-49RL39 lean_files={len(lean_files)} new_modules={len(added)} "
        f"preserved_sigs={preserved_total} dropped={dropped_total} changed={changed_total} "
        f"live_lakefile_removed={len(live_removed)} raw_delta={rl39_raw_after - rl39_raw_before:+d} "
        f"forbidden_hits={rl39_forbidden}"
    )


if __name__ == "__main__":
    main()
