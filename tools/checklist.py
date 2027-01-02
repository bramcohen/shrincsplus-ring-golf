#!/usr/bin/env python3
"""Closed Lean theorem checklist verifier and Markdown renderer (leaf-only model).

Design rules:
  - Units of work are [[leaf]] entries (~1 worker-day or less each).
  - [[group]] entries are pure groupings (no sha, job, owner, auditor, verdict).
    A group is checked automatically when all its descendant leaves are checked.
  - Headline progress is checked leaves / total leaves, plus counts of leaves by box.
  - --check flags:
      * any leaf missing module, theorem, or statement
      * any leaf with days_reported > 1.0 (must be split via primary)
      * any group with work fields (sha, job, owner, auditor, verdict, module, theorem, statement)
      * any cycle in group tree or leaf-premise DAG
      * any dangling premise or premise pointing to a group instead of a leaf
      * any leaf unreachable from the root group
      * any checked leaf depending on an unchecked leaf premise
      * auditor == owner, or job/SOUND without sha

Usage:
  python3 -B tools/checklist.py --check
  python3 -B tools/checklist.py --render
"""
import argparse
import pathlib
import sys
import tomllib
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOML_PATH = ROOT / "docs" / "lean" / "checklist.toml"
MD_PATH = ROOT / "docs" / "lean" / "CHECKLIST.md"

REQUIRED_LEAF_FIELDS = (
    "id", "module", "theorem", "statement", "premises",
    "owner", "est_days", "sha", "job", "auditor", "verdict",
)
REQUIRED_GROUP_FIELDS = ("id", "title", "children")
FORBIDDEN_GROUP_FIELDS = (
    "sha", "job", "owner", "auditor", "verdict",
    "module", "theorem", "statement", "premises", "est_days", "days_reported",
)
MAX_LEAF_DAYS = 1.0


def load_data(path: pathlib.Path = TOML_PATH):
    with path.open("rb") as f:
        return tomllib.load(f)


def leaf_boxes(lf: dict) -> tuple[bool, bool, bool]:
    written = bool(lf["sha"].strip())
    built = bool(lf["job"].strip())
    audited = (
        bool(lf["auditor"].strip())
        and lf["auditor"].strip() != lf["owner"].strip()
        and lf["verdict"].strip() == "SOUND"
    )
    return written, built, audited


def is_leaf_checked(lf: dict) -> bool:
    w, b, a = leaf_boxes(lf)
    return w and b and a


def box_label(lf: dict) -> str:
    w, b, a = leaf_boxes(lf)
    if w and b and a:
        return "checked"
    if b and not a:
        return "built"
    if a and not b:
        return "audited_not_built"
    if w:
        return "written"
    return "unwritten"


def check_checklist(data: dict) -> tuple[list[str], dict]:
    errors: list[str] = []
    meta = data.get("meta", {})
    root_id = meta.get("root", "CERT")
    allowed_auditors = set(meta.get("auditors", []))
    groups = data.get("group", [])
    leaves = data.get("leaf", [])
    gates = data.get("gate", [])

    group_by_id: dict[str, dict] = {}
    leaf_by_id: dict[str, dict] = {}

    # 1. Validate groups (pure grouping, zero work fields)
    for idx, g in enumerate(groups):
        for f in REQUIRED_GROUP_FIELDS:
            if f not in g:
                errors.append(f"group[{idx}] missing field {f!r}")
        gid = g.get("id", "")
        if not gid:
            errors.append(f"group[{idx}] has empty id")
            continue
        if gid in group_by_id:
            errors.append(f"duplicate group id {gid!r}")
        group_by_id[gid] = g
        for bad in FORBIDDEN_GROUP_FIELDS:
            if bad in g:
                errors.append(f"group {gid}: forbidden work field {bad!r} (groups do no work)")
        if not isinstance(g.get("children"), list) or not g["children"]:
            errors.append(f"group {gid}: children must be a non-empty list")

    # 2. Validate leaves
    for idx, lf in enumerate(leaves):
        for f in REQUIRED_LEAF_FIELDS:
            if f not in lf:
                errors.append(f"leaf[{idx}] missing field {f!r}")
        lid = lf.get("id", "")
        if not lid:
            errors.append(f"leaf[{idx}] has empty id")
            continue
        if lid in leaf_by_id or lid in group_by_id:
            errors.append(f"duplicate id {lid!r}")
        leaf_by_id[lid] = lf
        if not lf.get("module", "").strip():
            errors.append(f"leaf {lid}: empty module")
        if not lf.get("theorem", "").strip():
            errors.append(f"leaf {lid}: empty theorem")
        if not lf.get("statement", "").strip():
            errors.append(f"leaf {lid}: empty statement")
        if not isinstance(lf.get("premises"), list):
            errors.append(f"leaf {lid}: premises must be a list")
        est = lf.get("est_days")
        if not isinstance(est, (int, float)) or isinstance(est, bool):
            errors.append(f"leaf {lid}: est_days must be a number in (0, {MAX_LEAF_DAYS}]")
        elif est <= 0 or est > MAX_LEAF_DAYS:
            errors.append(
                f"leaf {lid}: est_days={est} out of range (0, {MAX_LEAF_DAYS}] (split via primary)"
            )
        days = float(lf.get("days_reported", 0.0))
        if days > MAX_LEAF_DAYS:
            errors.append(
                f"leaf {lid}: days_reported={days} exceeds {MAX_LEAF_DAYS} (split via primary)"
            )
        if lf.get("auditor", "").strip():
            aud = lf["auditor"].strip()
            if aud == lf.get("owner", "").strip():
                errors.append(f"leaf {lid}: auditor cannot equal owner ({lf['owner']!r})")
            if allowed_auditors and aud not in allowed_auditors:
                errors.append(f"leaf {lid}: auditor {aud!r} not in meta.auditors ({sorted(allowed_auditors)})")
        if lf.get("job", "").strip() and not lf.get("sha", "").strip():
            errors.append(f"leaf {lid}: job recorded without sha")
        if lf.get("verdict", "").strip() == "SOUND" and not lf.get("sha", "").strip():
            errors.append(f"leaf {lid}: SOUND verdict recorded without sha")

    # 3. Validate group hierarchy: valid children, acyclicity, root reachability
    if root_id not in group_by_id:
        errors.append(f"root group {root_id!r} not found")

    for gid, g in group_by_id.items():
        for cid in g.get("children", []):
            if cid not in group_by_id and cid not in leaf_by_id:
                errors.append(f"group {gid}: unknown child id {cid!r}")

    gcolor: dict[str, int] = {}
    def gdfs(u: str, path: list[str]):
        gcolor[u] = 1
        for c in group_by_id[u].get("children", []):
            if c in group_by_id:
                if gcolor.get(c, 0) == 1:
                    cycle = " -> ".join(path[path.index(c):] + [c])
                    errors.append(f"group cycle detected: {cycle}")
                elif gcolor.get(c, 0) == 0:
                    gdfs(c, path + [c])
        gcolor[u] = 2

    for gid in group_by_id:
        if gcolor.get(gid, 0) == 0:
            gdfs(gid, [gid])

    reachable_leaves: set[str] = set()
    reachable_groups: set[str] = set()
    def collect_reach(gid: str):
        if gid in reachable_groups or gid not in group_by_id:
            return
        reachable_groups.add(gid)
        for c in group_by_id[gid].get("children", []):
            if c in leaf_by_id:
                reachable_leaves.add(c)
            elif c in group_by_id:
                collect_reach(c)

    if root_id in group_by_id:
        collect_reach(root_id)
        for lid in leaf_by_id:
            if lid not in reachable_leaves:
                errors.append(f"leaf {lid}: unreachable from root group {root_id!r}")
        for gid in group_by_id:
            if gid not in reachable_groups:
                errors.append(f"group {gid}: unreachable from root group {root_id!r}")

    # 4. Validate leaf-premise closure, acyclicity, and monotonicity
    for lid, lf in leaf_by_id.items():
        for pid in lf.get("premises", []):
            if pid in group_by_id:
                errors.append(f"leaf {lid}: premise {pid!r} is a group (premises must be leaves)")
            elif pid not in leaf_by_id:
                errors.append(f"leaf {lid}: unknown premise leaf id {pid!r}")

    lcolor: dict[str, int] = {}
    def ldfs(u: str, path: list[str]):
        lcolor[u] = 1
        for v in leaf_by_id[u].get("premises", []):
            if v not in leaf_by_id:
                continue
            if lcolor.get(v, 0) == 1:
                cycle = " -> ".join(path[path.index(v):] + [v])
                errors.append(f"leaf premise cycle detected: {cycle}")
            elif lcolor.get(v, 0) == 0:
                ldfs(v, path + [v])
        lcolor[u] = 2

    for lid in leaf_by_id:
        if lcolor.get(lid, 0) == 0:
            ldfs(lid, [lid])

    for lid, lf in leaf_by_id.items():
        if is_leaf_checked(lf):
            for pid in lf.get("premises", []):
                if pid in leaf_by_id and not is_leaf_checked(leaf_by_id[pid]):
                    errors.append(f"checked leaf {lid} depends on unchecked premise leaf {pid}")

    counts = Counter(box_label(lf) for lf in leaves)
    unowned = [lf["id"] for lf in leaves if lf.get("owner", "").strip() in ("", "unassigned")]
    at_risk = [lf["id"] for lf in leaves if lf.get("risk", "").strip()]
    stats = {
        "leaves_total": len(leaves),
        "groups_total": len(groups),
        "unwritten": counts["unwritten"],
        "written": counts["written"],
        "built": counts["built"],
        "audited_not_built": counts["audited_not_built"],
        "checked": counts["checked"],
        "unowned": len(unowned),
        "unowned_ids": unowned,
        "at_risk": len(at_risk),
        "at_risk_ids": at_risk,
        "gates_total": len(gates),
        "gates_pass": sum(1 for g in gates if g.get("status") == "PASS"),
    }
    return errors, stats


def render_markdown(data: dict, stats: dict) -> str:
    meta = data.get("meta", {})
    root_id = meta.get("root", "CERT")
    allowed_auditors = set(meta.get("auditors", []))
    groups = data.get("group", [])
    leaves = data.get("leaf", [])
    gates = data.get("gate", [])
    group_by_id = {g["id"]: g for g in groups}
    leaf_by_id = {lf["id"]: lf for lf in leaves}

    # Descendant leaf sets for group rollups
    desc_cache: dict[str, set[str]] = {}
    def desc_leaves(gid: str) -> set[str]:
        if gid in desc_cache:
            return desc_cache[gid]
        out: set[str] = set()
        for c in group_by_id[gid]["children"]:
            if c in leaf_by_id:
                out.add(c)
            elif c in group_by_id:
                out |= desc_leaves(c)
        desc_cache[gid] = out
        return out

    auditors_str = ", ".join(f"`{a}`" for a in meta.get("auditors", [])) or "—"
    lines = [
        "# Lean Proof Checklist (`images2752.Security` & `Certificate`)",
        "",
        f"> Auto-generated from `docs/lean/checklist.toml` (`{meta.get('version', '')}`) via `python3 -B tools/checklist.py --render`.",
        f"> Progress series: [PROGRESS.md](PROGRESS.md) | Active auditors: {auditors_str}.",
        "",
        f"## Headline: **{stats['checked']} / {stats['leaves_total']} leaves checked**",
        "",
        "Progress is counted **only over leaves** (units of work, ≤ ~1 worker-day each). Groups are for tree organization only and are checked automatically when all their descendant leaves are checked.",
        "",
        "| Leaf Bucket | Count | Meaning |",
        "| :--- | ---: | :--- |",
        f"| **Checked** | **{stats['checked']}** | Written (`sha`) + VM built (`job`, rc 0, no `sorryAx`) + independently audited (`SOUND`) |",
        f"| Built (awaiting audit) | {stats['built']} | Written + VM built, not yet audited `SOUND` |",
        f"| Audited (awaiting VM build) | {stats['audited_not_built']} | Written + audited `SOUND`, VM job not yet recorded |",
        f"| Written (awaiting VM + audit) | {stats['written']} | Written at a recorded `sha`, neither VM-built nor audited |",
        f"| Unwritten | {stats['unwritten']} | Not yet written (or only a premise pass-through) |",
        f"| **Total leaves** | **{stats['leaves_total']}** | Organized under {stats['groups_total']} grouping nodes rooted at `{root_id}` |",
        "",
        "## Gates",
        "",
        "| Gate | Criterion | Measured | Owner | Status |",
        "| :--- | :--- | :--- | :--- | :---: |",
    ]
    for g in gates:
        lines.append(
            f"| `{g['id']}` | {g['criterion']} | {g['measured']} | `{g['owner']}` | **{g['status']}** |"
        )

    at_risk_leaves = [leaf_by_id[lid] for lid in stats["at_risk_ids"]]
    if at_risk_leaves:
        lines += [
            "",
            f"## At-Risk / Refuted Leaves ({len(at_risk_leaves)})",
            "",
            "See also [ReaderRouteRisks2752.md](../reduction/ReaderRouteRisks2752.md) for the reader route risk summary.",
            "",
            "| Leaf ID | Owner | Module.Theorem | Risk / Refutation |",
            "| :--- | :--- | :--- | :--- |",
        ]
        for lf in at_risk_leaves:
            owner_cell = f"`{lf['owner']}`" if lf["owner"].strip() else "—"
            rk = lf["risk"].replace("|", "\\|")
            lines.append(f"| `{lf['id']}` | {owner_cell} | `{lf['module']}.{lf['theorem']}` | {rk} |")

    unowned_leaves = [leaf_by_id[lid] for lid in stats["unowned_ids"]]
    lines += [
        "",
        f"## Unowned Leaves ({len(unowned_leaves)})",
        "",
        "| Leaf ID | Est (d) | Module.Theorem | Statement |",
        "| :--- | ---: | :--- | :--- |",
    ]
    for lf in unowned_leaves:
        stmt = lf["statement"].replace("|", "\\|")
        lines.append(f"| `{lf['id']}` | {lf['est_days']:.2f} | `{lf['module']}.{lf['theorem']}` | `{stmt}` |")

    lines += [
        "",
        "## Tree View (Groups & Leaves)",
        "",
    ]

    def fmt_boxes(lf: dict) -> str:
        w, b, a = leaf_boxes(lf)
        return f"[{'x' if w else ' '}W {'x' if b else ' '}B {'x' if a else ' '}A]"

    def emit_node(nid: str, depth: int):
        indent = "  " * depth
        if nid in group_by_id:
            g = group_by_id[nid]
            dl = desc_leaves(nid)
            chk = sum(1 for lid in dl if is_leaf_checked(leaf_by_id[lid]))
            gmark = "x" if dl and chk == len(dl) else " "
            lines.append(
                f"{indent}- [{gmark}] **`{nid}`** *(group: {g['title']} — {chk}/{len(dl)} leaves)*"
            )
            for c in g["children"]:
                emit_node(c, depth + 1)
        elif nid in leaf_by_id:
            lf = leaf_by_id[nid]
            lmark = "x" if is_leaf_checked(lf) else " "
            owner_str = f"`{lf['owner']}`" if lf["owner"].strip() else "*unowned*"
            risk_tag = " **[AT RISK]**" if lf.get("risk", "").strip() else ""
            asm_link = " — [seams](../reduction/AssemblyInterfaces2752.md)" if nid.endswith(".ASM") else ""
            lines.append(
                f"{indent}- [{lmark}] **`{nid}`** {fmt_boxes(lf)}{risk_tag} `{lf['module']}.{lf['theorem']}` "
                f"(owner: {owner_str}){asm_link}"
            )

    if root_id in group_by_id:
        emit_node(root_id, 0)

    lines += [
        "",
        "## Full Leaf Table",
        "",
        "| Leaf ID | Boxes | Est (d) | Module.Theorem | Premise Leaves | Owner | SHA | Job | Auditor / Verdict | Statement |",
        "| :--- | :---: | ---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- |",
    ]
    for lf in leaves:
        prems = ", ".join(f"`{p}`" for p in lf["premises"]) if lf["premises"] else "—"
        aud = f"{lf['auditor']} ({lf['verdict']})" if lf["auditor"] else "—"
        sha = f"`{lf['sha']}`" if lf["sha"] else "—"
        job = f"`{lf['job']}`" if lf["job"] else "—"
        owner_cell = f"`{lf['owner']}`" if lf["owner"].strip() else "—"
        stmt = lf["statement"].replace("|", "\\|")
        lines.append(
            f"| `{lf['id']}` | `{fmt_boxes(lf)}` | {lf['est_days']:.2f} | `{lf['module']}.{lf['theorem']}` | {prems} | "
            f"{owner_cell} | {sha} | {job} | {aud} | `{stmt}` |"
        )
    lines.append("")
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="Verify closure, acyclicity, leaf/group rules, and box invariants")
    ap.add_argument("--render", action="store_true", help="Render docs/lean/CHECKLIST.md from checklist.toml")
    args = ap.parse_args()
    if not args.check and not args.render:
        args.check = True

    data = load_data()
    errors, stats = check_checklist(data)
    if args.check:
        if errors:
            for e in errors:
                print(f"ERROR: {e}", file=sys.stderr)
            sys.exit(1)
        print(
            f"CHECKLIST OK: leaves={stats['checked']}/{stats['leaves_total']} "
            f"(built={stats['built']} audited_not_built={stats['audited_not_built']} "
            f"written={stats['written']} unwritten={stats['unwritten']} "
            f"at_risk={stats['at_risk']} unowned={stats['unowned']}) "
            f"groups={stats['groups_total']} "
            f"gates={stats['gates_pass']}/{stats['gates_total']}"
        )
    if args.render:
        if errors:
            for e in errors:
                print(f"ERROR: {e}", file=sys.stderr)
            sys.exit(1)
        MD_PATH.write_text(render_markdown(data, stats))
        print(f"Wrote {MD_PATH} ({MD_PATH.stat().st_size:,} B)")
        built_all = stats["built"] + stats["checked"]
        print(
            f"PROGRESS COUNTS: {stats['leaves_total']}/{built_all}/{stats['audited_not_built']}/"
            f"{stats['written']}/{stats['unwritten']}/{stats['at_risk']} "
            f"(total={stats['leaves_total']} built={built_all} checked={stats['checked']} "
            f"audited_not_built={stats['audited_not_built']} written={stats['written']} "
            f"unwritten={stats['unwritten']} at_risk={stats['at_risk']})"
        )


if __name__ == "__main__":
    main()
