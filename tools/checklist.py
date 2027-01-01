#!/usr/bin/env python3
"""Closed Lean theorem checklist verifier and Markdown renderer.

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

REQUIRED_ITEM_FIELDS = (
    "id", "module", "theorem", "statement", "premises",
    "owner", "sha", "job", "auditor", "verdict",
)


def load_data(path: pathlib.Path = TOML_PATH):
    with path.open("rb") as f:
        return tomllib.load(f)


def item_boxes(it: dict) -> tuple[bool, bool, bool]:
    written = bool(it["sha"].strip())
    built = bool(it["job"].strip())
    audited = (
        bool(it["auditor"].strip())
        and it["auditor"].strip() != it["owner"].strip()
        and it["verdict"].strip() == "SOUND"
    )
    return written, built, audited


def is_checked(it: dict) -> bool:
    w, b, a = item_boxes(it)
    return w and b and a


def box_label(it: dict) -> str:
    w, b, a = item_boxes(it)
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
    items = data.get("item", [])
    gates = data.get("gate", [])
    by_id: dict[str, dict] = {}

    for idx, it in enumerate(items):
        for field in REQUIRED_ITEM_FIELDS:
            if field not in it:
                errors.append(f"item[{idx}] missing field {field!r}")
        iid = it.get("id", "")
        if not iid:
            errors.append(f"item[{idx}] has empty id")
            continue
        if iid in by_id:
            errors.append(f"duplicate item id {iid!r}")
        by_id[iid] = it
        if not it.get("module", "").strip():
            errors.append(f"item {iid}: empty module")
        if not it.get("theorem", "").strip():
            errors.append(f"item {iid}: empty theorem")
        if not it.get("statement", "").strip():
            errors.append(f"item {iid}: empty statement")
        if not isinstance(it.get("premises"), list):
            errors.append(f"item {iid}: premises must be a list")
        if it.get("auditor", "").strip() and it["auditor"].strip() == it.get("owner", "").strip():
            errors.append(f"item {iid}: auditor cannot equal owner ({it['owner']!r})")
        if it.get("job", "").strip() and not it.get("sha", "").strip():
            errors.append(f"item {iid}: job recorded without sha")
        if it.get("verdict", "").strip() == "SOUND" and not it.get("sha", "").strip():
            errors.append(f"item {iid}: SOUND verdict recorded without sha")

    # 1. Closure: every premise id exists
    for iid, it in by_id.items():
        for pid in it.get("premises", []):
            if pid not in by_id:
                errors.append(f"item {iid}: unknown premise id {pid!r}")

    # 2. Acyclicity: DFS 3-color check
    color: dict[str, int] = {}
    def dfs(u: str, path: list[str]):
        color[u] = 1
        for v in by_id[u].get("premises", []):
            if v not in by_id:
                continue
            if color.get(v, 0) == 1:
                cycle = " -> ".join(path[path.index(v):] + [v])
                errors.append(f"cycle detected: {cycle}")
            elif color.get(v, 0) == 0:
                dfs(v, path + [v])
        color[u] = 2

    for iid in by_id:
        if color.get(iid, 0) == 0:
            dfs(iid, [iid])

    # 3. Monotonicity: no checked item depends on an unchecked premise
    for iid, it in by_id.items():
        if is_checked(it):
            for pid in it.get("premises", []):
                if pid in by_id and not is_checked(by_id[pid]):
                    errors.append(f"checked item {iid} depends on unchecked premise {pid}")

    counts = Counter(box_label(it) for it in items)
    unowned = [it["id"] for it in items if it.get("owner", "").strip() in ("", "unassigned")]
    stats = {
        "total": len(items),
        "unwritten": counts["unwritten"],
        "written": counts["written"],
        "built": counts["built"],
        "audited_not_built": counts["audited_not_built"],
        "checked": counts["checked"],
        "unowned": len(unowned),
        "unowned_ids": unowned,
        "gates_total": len(gates),
        "gates_pass": sum(1 for g in gates if g.get("status") == "PASS"),
    }
    return errors, stats


def render_markdown(data: dict, stats: dict) -> str:
    meta = data.get("meta", {})
    items = data.get("item", [])
    gates = data.get("gate", [])
    by_id = {it["id"]: it for it in items}

    lines = [
        "# Lean Proof Checklist (`images2752.Security` & `Certificate`)",
        "",
        f"> Auto-generated from `docs/lean/checklist.toml` (`{meta.get('version', '')}`) via `python3 -B tools/checklist.py --render`.",
        "",
        "## Summary Counts",
        "",
        "| Bucket | Count | Meaning |",
        "| :--- | ---: | :--- |",
        f"| **Checked** | **{stats['checked']}** | Written (`sha`) + VM built (`job`, rc 0, no `sorryAx`) + independently audited (`SOUND`) |",
        f"| Built (awaiting audit) | {stats['built']} | Written + VM built, not yet audited `SOUND` |",
        f"| Audited (awaiting VM build) | {stats['audited_not_built']} | Written + audited `SOUND`, VM job not yet recorded |",
        f"| Written (awaiting VM + audit) | {stats['written']} | Written at a recorded `sha`, neither VM-built nor audited |",
        f"| Unwritten | {stats['unwritten']} | Not yet written (or only a premise pass-through) |",
        f"| **Total items** | **{stats['total']}** | Closed dependency graph rooted at `CERT` |",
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

    unowned_items = [by_id[iid] for iid in stats["unowned_ids"]]
    lines += [
        "",
        f"## Unowned Items ({len(unowned_items)})",
        "",
        "| ID | Module.Theorem | Statement |",
        "| :--- | :--- | :--- |",
    ]
    for it in unowned_items:
        stmt = it["statement"].replace("|", "\\|")
        lines.append(f"| `{it['id']}` | `{it['module']}.{it['theorem']}` | `{stmt}` |")

    lines += [
        "",
        "## Dependency Tree",
        "",
    ]

    def fmt_boxes(it: dict) -> str:
        w, b, a = item_boxes(it)
        return f"[{'x' if w else ' '}W {'x' if b else ' '}B {'x' if a else ' '}A]"

    shown_in_tree: set[str] = set()

    def emit_tree(iid: str, depth: int):
        it = by_id[iid]
        indent = "  " * depth
        check_mark = "x" if is_checked(it) else " "
        ref_note = " *(see above)*" if iid in shown_in_tree else ""
        owner_str = f"`{it['owner']}`" if it["owner"].strip() else "*unowned*"
        lines.append(
            f"{indent}- [{check_mark}] **`{iid}`** {fmt_boxes(it)} `{it['module']}.{it['theorem']}` "
            f"(owner: {owner_str}){ref_note}"
        )
        if iid in shown_in_tree:
            return
        shown_in_tree.add(iid)
        for pid in it["premises"]:
            if pid in by_id:
                emit_tree(pid, depth + 1)

    if "CERT" in by_id:
        emit_tree("CERT", 0)
    for it in items:
        if it["id"] not in shown_in_tree:
            emit_tree(it["id"], 0)

    lines += [
        "",
        "## Full Item Table",
        "",
        "| ID | Boxes | Module.Theorem | Premises | Owner | SHA | Job | Auditor / Verdict | Statement |",
        "| :--- | :---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- |",
    ]
    for it in items:
        prems = ", ".join(f"`{p}`" for p in it["premises"]) if it["premises"] else "—"
        aud = f"{it['auditor']} ({it['verdict']})" if it["auditor"] else "—"
        sha = f"`{it['sha']}`" if it["sha"] else "—"
        job = f"`{it['job']}`" if it["job"] else "—"
        stmt = it["statement"].replace("|", "\\|")
        owner_cell = f"`{it['owner']}`" if it["owner"].strip() else "—"
        lines.append(
            f"| `{it['id']}` | `{fmt_boxes(it)}` | `{it['module']}.{it['theorem']}` | {prems} | "
            f"{owner_cell} | {sha} | {job} | {aud} | `{stmt}` |"
        )
    lines.append("")
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="Verify closure, acyclicity, and box invariants")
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
            f"CHECKLIST OK: total={stats['total']} checked={stats['checked']} "
            f"built={stats['built']} audited_not_built={stats['audited_not_built']} "
            f"written={stats['written']} unwritten={stats['unwritten']} "
            f"unowned={stats['unowned']} "
            f"gates={stats['gates_pass']}/{stats['gates_total']}"
        )
    if args.render:
        if errors:
            for e in errors:
                print(f"ERROR: {e}", file=sys.stderr)
            sys.exit(1)
        MD_PATH.write_text(render_markdown(data, stats))
        print(f"Wrote {MD_PATH} ({MD_PATH.stat().st_size:,} B)")


if __name__ == "__main__":
    main()
