#!/usr/bin/env python3
"""Compact all Uniform2754Load*Stage*.lean files (RS-52) via Tree.join4/join8p/join8/join16/join64."""

from __future__ import annotations

import re
from pathlib import Path

SRC_DIR = Path(__file__).resolve().parent.parent / "src"

THM_RE = re.compile(
    r"^theorem (\S+) : (Tree\.test \S+ \S+ = true) :=(.*?)(?=\n(?:theorem |#print |end )|\Z)",
    re.M | re.S,
)


def compact_file(path: Path) -> tuple[int, int, str | None, set[str]]:
    txt = path.read_text()
    old_sz = len(txt.encode("utf-8"))

    thms = [(m.group(1), m.group(2), m.group(3).strip()) for m in THM_RE.finditer(txt)]
    if not thms:
        return old_sz, old_sz, None, set()

    dec = sum(1 for _, _, b in thms if b == "by decide +kernel")
    joins = sum(1 for _, _, b in thms if b.startswith("Tree.join "))
    if len(thms) != dec + joins:
        return old_sz, old_sz, None, set()

    final_name, final_ty, final_body = thms[-1]
    dropped = {name for name, _, _ in thms[:-1]}

    if dec == 8 and joins == 7:
        proof = "Tree.join8 _ _"
    elif dec == 16 and joins == 15:
        proof = "Tree.join16 _ _"
    elif dec == 64 and joins == 63:
        proof = "Tree.join64 _ _"
    elif dec == 0 and joins == 3:
        # 4 leaf args from the 2 child joins
        m_l = re.search(r"Tree\.join _ \S+ (\S+) (\S+)", thms[0][2])
        m_r = re.search(r"Tree\.join _ \S+ (\S+) (\S+)", thms[1][2])
        assert m_l and m_r, path.name
        proof = f"Tree.join4 _ _ {m_l.group(1)} {m_l.group(2)} {m_r.group(1)} {m_r.group(2)}"
    elif dec == 0 and joins in (5, 7):
        # 8 leaf args from the 4 bottom joins
        bottom = [t[2] for t in thms[:-1] if not any(tok in dropped for tok in re.findall(r"\bq\d+[LR]*\b", t[2]))]
        assert len(bottom) == 4, (path.name, len(bottom))
        args = []
        for b in bottom:
            mb = re.search(r"Tree\.join _ \S+ (\S+) (\S+)", b)
            assert mb, (path.name, b)
            args.extend([mb.group(1), mb.group(2)])
        proof = "Tree.join8p _ _ " + " ".join(args)
    else:
        # dec=0, joins=1 or dec=1, joins=0: just strip boilerplate lines
        proof = final_body
        dropped = set()

    # Keep imports, namespace, and essential set_option lines; drop noncomputable section, unusedVariables, #print axioms
    imports = [ln for ln in txt.splitlines() if ln.startswith("import ")]
    ns_m = re.search(r"^namespace (\S+)", txt, re.M)
    assert ns_m, path.name
    ns = ns_m.group(1)
    opts = [
        ln
        for ln in txt.splitlines()
        if ln.startswith("set_option ") and "unusedVariables" not in ln
    ]

    out_lines = (
        imports
        + [f"namespace {ns}"]
        + opts
        + [f"theorem {final_name} : {final_ty} := {proof}", f"end {ns}", ""]
    )
    new_txt = "\n".join(out_lines)
    path.write_text(new_txt)
    return old_sz, len(new_txt.encode("utf-8")), final_name, dropped


def main():
    targets = sorted(SRC_DIR.glob("Uniform2754Load*Stage*.lean"))
    tot_old = tot_new = 0
    all_dropped: set[str] = set()
    kept_finals: set[str] = set()
    for p in targets:
        o, n, fn, dr = compact_file(p)
        tot_old += o
        tot_new += n
        if fn:
            kept_finals.add(fn)
        all_dropped |= dr

    # Strict per-file import-export verification: every q* ref in any Load*Stage* file
    # must be defined in that file or exported by one of its direct imports!
    exports_by_mod: dict[str, set[str]] = {}
    for p in targets:
        txt = p.read_text()
        exports_by_mod[p.stem] = set(re.findall(r"^theorem (\S+)", txt, re.M))

    bad_refs = 0
    for p in targets:
        txt = p.read_text()
        imps = [ln.split()[1] for ln in txt.splitlines() if ln.startswith("import ")]
        avail = set(exports_by_mod[p.stem])
        for imp in imps:
            avail |= exports_by_mod.get(imp, set())
        for m in re.finditer(r"^theorem \S+ : [^\n]+ := ([^\n]+)", txt, re.M):
            for tok in re.findall(r"\bq\d+[LR]*\b", m.group(1)):
                if tok not in avail:
                    print("DANGLING REF:", p.name, tok)
                    bad_refs += 1
    assert bad_refs == 0, f"{bad_refs} dangling per-file refs!"
    print(f"Compacted {len(targets)} Load*Stage* files: {tot_old:,} -> {tot_new:,} B ({tot_new - tot_old:+,} B, {100*(tot_new-tot_old)/tot_old:.1f}%), dropped {len(all_dropped):,} intermediate thms, 0 per-file dangling refs!")


if __name__ == "__main__":
    main()
