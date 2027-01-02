#!/usr/bin/env python3
"""
Reproducible independent audit script for RA-67 strict 1-parent chain folds:
  - d40c587259616979cd21abb4cdb1f17dbb5dccd5 (RS-87: 304 ChainWarm* + ChainLate* -> 85 hosts)
  - de44efa25e27aa5909bd3f71da4f125a440e3482 (RS-75: 111 Alias29Contacts* + Alias29Column* -> 70 hosts)
  - bd06b462b724531aa4557aa5b3c3f97f58e39595 (RS-76/61/82: 96 Alias29{Pin,Tree}* + IncompleteD* + ChainOrdered* -> 45 hosts)
  - 750f91cd0a22635f22de7e484d6e55839a5a9322 (558 Uniform2754{Load,Outside,Rim,Late}* -> 124 hosts)
  - 2bc4021fc2be1db61e4f231ea6bf91ef9d0591eb (186 Alias29{Check,Ring,External,Header}* + Uniform2754{Final,Small,Images,PairedLow}* -> 70 hosts)
  - b2cc6cc719b03a1af6b3c2124aa543357a8d5264 (56 tail Uniform2754{Chain,Transport,Block,Ordinary}* + Alias29Field* -> 36 hosts)
"""
from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "generators"))
import Base85PackR3
import MinSyntaxR1

BASE = "1aac672a7dab871296b68ac87e17e75f8b93ef83"
RA67_COMMITS = [
    ("d40c587259", "d40c587259616979cd21abb4cdb1f17dbb5dccd5"),
    ("de44efa25e", "de44efa25e27aa5909bd3f71da4f125a440e3482"),
    ("bd06b462b7", "bd06b462b724531aa4557aa5b3c3f97f58e39595"),
    ("750f91cd0a", "750f91cd0a22635f22de7e484d6e55839a5a9322"),
    ("2bc4021fc2", "2bc4021fc2be1db61e4f231ea6bf91ef9d0591eb"),
    ("b2cc6cc719", "b2cc6cc719b03a1af6b3c2124aa543357a8d5264"),
]
ROOTS_2 = ("Uniform2752CertificateReduced", "Images2752")

FORBID_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|bv_decide|implemented_by|macro|syntax|elab)\b"
)
STR_RE = re.compile(r'"([^"\\]|\\.)*"')
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.M)
IMPORT_LINE_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)\s*$")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(private\s+|protected\s+)?(?:noncomputable\s+)?(?:partial\s+)?"
    r"(def|abbrev|theorem|lemma|opaque|inductive|structure|class)\s+([A-Za-z0-9_'.«»]+)"
)
OPT_RE = re.compile(r"^set_option\s+(\S+)\s+(\S+)\s*$")
NUMERIC_OPTS = {
    "maxHeartbeats",
    "maxRecDepth",
    "exponentiation.threshold",
    "synthInstance.maxHeartbeats",
    "synthInstance.maxSize",
}


def git(*args: str, text: bool = True):
    return subprocess.check_output(["git", "-C", str(REPO), *args], text=text)


def r1_body_len(raw_bytes: bytes, mod_name: str) -> int:
    text = raw_bytes.decode("utf-8")
    if (
        mod_name not in ("Uniform2752CertificateReduced", "Base85Codec2752")
        and not mod_name.startswith("ShrincsGolf.")
    ):
        text = Base85PackR3.pack_hex_literals(text)[0]
    minified = MinSyntaxR1.minify_source(text, {}, tighten_delims=True)
    lines = [ln for ln in minified.splitlines(keepends=True) if not ln.startswith("import ")]
    return len("".join(lines).encode("utf-8"))


def load_tree_sources(tree_ref: str):
    ls = git("ls-tree", "-r", tree_ref, "src")
    mod_to_sha = {}
    for line in ls.splitlines():
        parts = line.split("\t")
        if len(parts) == 2 and parts[1].endswith(".lean"):
            mod_to_sha[parts[1][4:-5].replace("/", ".")] = parts[0].split()[2]
    unique_shas = list(dict.fromkeys(mod_to_sha.values()))
    proc = subprocess.Popen(
        ["git", "-C", str(REPO), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    out, _ = proc.communicate(("\n".join(unique_shas) + "\n").encode())
    sha_to_bytes = {}
    pos = 0
    while pos < len(out):
        nl = out.index(b"\n", pos)
        sha, _, sz_s = out[pos:nl].decode().split()
        sz = int(sz_s)
        sha_to_bytes[sha] = out[nl + 1 : nl + 1 + sz]
        pos = nl + 1 + sz + 1
    raw_imports = {}
    for mod, sha in mod_to_sha.items():
        head = sha_to_bytes[sha][:16384].decode("utf-8", errors="replace")
        raw_imports[mod] = IMPORT_RE.findall(head)
    return mod_to_sha, sha_to_bytes, raw_imports


def reachable_mods(all_mods: set[str], imps: dict[str, list[str]], roots=ROOTS_2) -> set[str]:
    todo = [r for r in roots if r in all_mods]
    seen = set()
    while todo:
        m = todo.pop()
        if m not in seen and m in all_mods:
            seen.add(m)
            for i in imps.get(m, ()):
                if i in all_mods and i not in seen:
                    todo.append(i)
    return seen


def check_dag_acyclicity(imp_map: dict[str, list[str]], label: str) -> None:
    state = {}
    for start in imp_map:
        if state.get(start, 0) != 0:
            continue
        stack = [(start, 0)]
        state[start] = 1
        while stack:
            u, idx = stack[-1]
            nbrs = [v for v in imp_map.get(u, ()) if v in imp_map]
            if idx < len(nbrs):
                stack[-1] = (u, idx + 1)
                v = nbrs[idx]
                st = state.get(v, 0)
                if st == 1:
                    raise AssertionError(f"Import cycle in {label}: {v}")
                if st == 0:
                    state[v] = 1
                    stack.append((v, 0))
            else:
                state[u] = 2
                stack.pop()


def strip_comments_keep_lines(text: str) -> str:
    s = STR_RE.sub('""', text)

    def repl_block(m):
        return "".join("\n" if c == "\n" else " " for c in m.group(0))

    prev = None
    while prev != s and "/-" in s:
        prev = s
        s = re.sub(r"/\-(?:(?!/\-|\-/).)*?\-/", repl_block, s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def count_typeless_theorems(clean_txt: str) -> int:
    cnt = 0
    for tm in re.finditer(
        r"^[ \t]*(?:private\s+|protected\s+)?theorem\s+[A-Za-z0-9_'.«»]+([\s\S]*?)(?::=|\n[ \t]*\|)",
        clean_txt,
        re.M,
    ):
        if ":" not in tm.group(1):
            cnt += 1
    return cnt


def check_scope_balance_and_decls(text: str, fname: str):
    clean = strip_comments_keep_lines(text)
    stack = []
    decls = []
    lines = clean.splitlines()
    for idx, raw_ln in enumerate(lines):
        ln = raw_ln.strip()
        if not ln:
            continue
        if re.match(r"^open\b.*\bin\s*$", ln):
            nxt = next((lines[j].strip() for j in range(idx + 1, len(lines)) if lines[j].strip()), "")
            assert nxt and not nxt.startswith(
                ("end", "section", "namespace", "set_option", "#print", "open ")
            ), (fname, idx + 1, ln, nxt)
        if raw_ln == raw_ln.lstrip():
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_'.«»]+)\s*$", ln)
            if m_ns:
                stack.append(("namespace", m_ns.group(1).split(".")))
                continue
            m_sec = re.match(r"^(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_'.«»]+))?\s*$", ln)
            if m_sec:
                nm = m_sec.group(1)
                stack.append(("section", [nm] if nm else []))
                continue
            if re.match(r"^mutual\s*$", ln):
                stack.append(("mutual", []))
                continue
            m_end = re.match(r"^end(?:\s+([A-Za-z0-9_'.«»]+))?\s*$", ln)
            if m_end:
                nm = m_end.group(1)
                assert stack, (fname, idx + 1, ln)
                if nm is None:
                    kind, parts = stack.pop()
                    assert kind != "namespace" and not (kind == "section" and parts), (
                        fname,
                        idx + 1,
                        kind,
                        parts,
                    )
                else:
                    rem = nm.split(".")
                    while rem:
                        while stack and stack[-1] == ("section", []):
                            stack.pop()
                        assert stack, (fname, idx + 1, nm)
                        kind, parts = stack.pop()
                        assert len(parts) <= len(rem) and rem[-len(parts) :] == parts, (
                            fname,
                            idx + 1,
                            nm,
                            parts,
                        )
                        rem = rem[: -len(parts)]
                continue
        dm = DECL_RE.match(raw_ln)
        if dm and raw_ln == raw_ln.lstrip():
            vis = (dm.group(1) or "").strip()
            ns_flat = tuple(p for k, ps in stack if k == "namespace" for p in ps)
            decls.append((vis == "private", dm.group(2), ns_flat, dm.group(3)))
    return decls


def parse_file_structure(text: str, fname: str):
    lines = text.splitlines()
    i = 0
    n = len(lines)
    imports = []
    while i < n:
        s = lines[i].strip()
        if not s:
            i += 1
            continue
        m = IMPORT_LINE_RE.match(s)
        if m:
            imports.append(m.group(1))
            i += 1
        else:
            break

    ns_stack = []
    ns_open_seq = []
    has_noncomp = False
    options = {}
    local_notations = []
    attrs = []
    while i < n:
        s = lines[i].strip()
        if not s or s.startswith("--"):
            i += 1
            continue
        if s.startswith("/-") and not s.startswith("/--"):
            while i < n and "-/" not in lines[i]:
                i += 1
            if i < n:
                i += 1
            continue
        m_ns = re.match(r"^namespace\s+(\S+)\s*$", s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            ns_open_seq.append(("ns", m_ns.group(1)))
            i += 1
            continue
        if s.startswith("open ") and not re.search(r"\bin\s*$", s):
            ns_open_seq.append(("open", s))
            i += 1
            continue
        if s == "noncomputable section":
            has_noncomp = True
            i += 1
            continue
        om = OPT_RE.match(s)
        if om:
            k_opt, v_opt = om.group(1), om.group(2)
            if k_opt in options and k_opt in NUMERIC_OPTS:
                options[k_opt] = str(max(int(options[k_opt]), int(v_opt)))
            else:
                options[k_opt] = v_opt
            i += 1
            continue
        if s.startswith("local notation"):
            local_notations.append(s)
            i += 1
            continue
        if s.startswith("attribute ["):
            attrs.append(s)
            i += 1
            continue
        break

    clean_rest = strip_comments_keep_lines("\n".join(lines[i:])).splitlines()
    inner_depth = 0
    end_rel = len(clean_rest)
    for r_idx, cln in enumerate(clean_rest):
        if cln == cln.lstrip():
            cs = cln.strip()
            if (
                re.match(r"^(?:noncomputable\s+)?section(?:\s+\S+)?$", cs)
                or re.match(r"^namespace\s+\S+$", cs)
                or cs == "mutual"
            ):
                inner_depth += 1
            elif re.match(r"^end(?:\s+\S+)?$", cs):
                if inner_depth > 0:
                    inner_depth -= 1
                else:
                    end_rel = r_idx
                    break
    assert inner_depth == 0, (fname, inner_depth)
    for r_idx in range(end_rel, len(clean_rest)):
        cs = clean_rest[r_idx].strip()
        if cs:
            assert re.match(r"^end(?:\s+\S+)?$", cs), (fname, cs)

    return {
        "imports": imports,
        "ns": tuple(ns_stack),
        "opens": tuple(ns_open_seq),
        "noncomp": has_noncomp,
        "options": options,
        "local_notations": local_notations,
        "attrs": attrs,
        "body_lines": lines[i : i + end_rel],
    }


def norm_body(lst: list[str]) -> tuple[str, ...]:
    cleaned = strip_comments_keep_lines("\n".join(lst)).splitlines()
    return tuple(
        ln.rstrip()
        for ln in cleaned
        if ln.strip() and not re.match(r"^\s*#print\s+axioms\b", ln)
    )


def split_sections_and_tail(lines_slice: list[str]):
    pos = 0
    nb = len(lines_slice)
    secs = []
    while pos < nb:
        while pos < nb and not lines_slice[pos].strip():
            pos += 1
        if pos < nb and lines_slice[pos] == "section":
            start_s = pos + 1
            depth = 1
            pos += 1
            while pos < nb and depth > 0:
                ln = lines_slice[pos]
                if ln == ln.lstrip():
                    ls = ln.strip()
                    if (
                        re.match(r"^(?:noncomputable\s+)?section(?:\s+\S+)?$", ls)
                        or re.match(r"^namespace\s+\S+$", ls)
                        or ls == "mutual"
                    ):
                        depth += 1
                    elif re.match(r"^end(?:\s+\S+)?$", ls):
                        depth -= 1
                pos += 1
            assert depth == 0
            secs.append(lines_slice[start_s : pos - 1])
        else:
            break
    return secs, lines_slice[pos:]


def audit_commit(short_sha: str, full_sha: str, base_mods, base_bytes, base_imps, base_importers, base_ctl):
    assert git("rev-parse", f"{full_sha}^").strip() == BASE
    raw_dt = git("diff-tree", "--no-commit-id", "-r", full_sha).splitlines()
    files = []
    mod_new_sha = {}
    for sl in raw_dt:
        meta, f = sl.split("\t", 1)
        parts = meta.split()
        assert parts[4] == "M" and f.startswith("src/") and f.endswith(".lean")
        assert not f.startswith("src/ShrincsGolf")
        files.append(f)
        mod_new_sha[f[4:-5]] = parts[3]
    files.sort()

    unique_shas = list(dict.fromkeys(mod_new_sha.values()))
    proc = subprocess.Popen(
        ["git", "-C", str(REPO), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    out, _ = proc.communicate(("\n".join(unique_shas) + "\n").encode())
    new_bytes_patch = {}
    pos = 0
    while pos < len(out):
        nl = out.index(b"\n", pos)
        bsha, _, sz_s = out[pos:nl].decode().split()
        sz = int(sz_s)
        new_bytes_patch[bsha] = out[nl + 1 : nl + 1 + sz]
        pos = nl + 1 + sz + 1

    new_imps = dict(base_imps)
    for mod, bsha in mod_new_sha.items():
        head = new_bytes_patch[bsha][:16384].decode("utf-8", errors="replace")
        new_imps[mod] = IMPORT_RE.findall(head)
    check_dag_acyclicity(new_imps, short_sha)

    stubs = {}
    hosts = []
    old_raw = new_raw = old_r1 = new_r1 = 0
    for f in files:
        mod = f[4:-5]
        ob = base_bytes[base_mods[mod]]
        nb = new_bytes_patch[mod_new_sha[mod]]
        old_raw += len(ob)
        new_raw += len(nb)
        old_r1 += r1_body_len(ob, mod)
        new_r1 += r1_body_len(nb, mod)
        ntxt = nb.decode("utf-8")
        for sm in STR_RE.finditer(ntxt):
            lit = sm.group(0)
            assert "--" not in lit and "/-" not in lit and "-/" not in lit
        assert not FORBID_RE.search(strip_comments_keep_lines(ntxt))
        non_empty = [ln.strip() for ln in ntxt.splitlines() if ln.strip()]
        if len(non_empty) == 1 and IMPORT_LINE_RE.match(non_empty[0]):
            stubs[mod] = IMPORT_LINE_RE.match(non_empty[0]).group(1)
        else:
            hosts.append(mod)

    host_set = set(hosts)
    children_by_host = defaultdict(list)
    for smod, thost in stubs.items():
        assert thost in host_set
        children_by_host[thost].append(smod)

    new_ctl = reachable_mods(set(base_mods), new_imps)
    for smod, thost in stubs.items():
        assert smod not in new_ctl
        allowed = {thost} | set(children_by_host[thost])
        live_imps = {m for m in base_importers[smod] if m in base_ctl}
        assert live_imps.issubset(allowed)

    for hmod in hosts:
        hfile = f"src/{hmod}.lean"
        htxt_new = new_bytes_patch[mod_new_sha[hmod]].decode("utf-8")
        check_scope_balance_and_decls(htxt_new, hfile)
        kids = children_by_host[hmod]
        assert kids

        new_tl = count_typeless_theorems(strip_comments_keep_lines(htxt_new))
        old_tl = sum(
            count_typeless_theorems(strip_comments_keep_lines(base_bytes[base_mods[m]].decode("utf-8")))
            for m in [hmod] + kids
        )
        assert new_tl == old_tl

        p_new = parse_file_structure(htxt_new, hfile)
        p_hold = parse_file_structure(base_bytes[base_mods[hmod]].decode("utf-8"), hfile)
        p_kids = {
            c: parse_file_structure(base_bytes[base_mods[c]].decode("utf-8"), f"src/{c}.lean")
            for c in kids
        }
        group_set = {hmod} | set(kids)
        exp_imps = (set(p_hold["imports"]) | set().union(*(p_kids[c]["imports"] for c in kids))) - group_set
        assert set(p_new["imports"]) == exp_imps

        all_members = [p_kids[c] for c in kids] + [p_hold]
        for c in kids:
            pk = p_kids[c]
            for field in ("ns", "opens", "noncomp", "local_notations", "attrs"):
                assert pk[field] == p_hold[field] == p_new[field]

        all_opts = set().union(*(m["options"].keys() for m in all_members), p_new["options"].keys())
        for ok in all_opts:
            vals = [m["options"].get(ok) for m in all_members]
            nval = p_new["options"].get(ok)
            if ok in NUMERIC_OPTS:
                ivals = [int(v) for v in vals if v is not None]
                assert nval is not None
                n_int = int(nval)
                if 0 not in ivals:
                    assert n_int > 0 and n_int >= max(ivals)
            else:
                assert len(set(vals)) == 1 and nval == vals[0]

        kid_by_body = defaultdict(list)
        for c in kids:
            kid_by_body[norm_body(p_kids[c]["body_lines"])].append(c)

        def flatten_tree(sec_body):
            if norm_body(sec_body) in kid_by_body:
                return [sec_body]
            sub_secs, sub_tail = split_sections_and_tail(sec_body)
            assert sub_secs
            res = []
            for ss in sub_secs:
                res.extend(flatten_tree(ss))
            res.append(sub_tail)
            return res

        top_secs, host_tail = split_sections_and_tail(p_new["body_lines"])
        extracted = []
        for ts in top_secs:
            extracted.extend(flatten_tree(ts))
        assert len(extracted) == len(kids)
        assert norm_body(host_tail) == norm_body(p_hold["body_lines"])

        ordered_kids = []
        used = set()
        for sb in extracted:
            cands = [c for c in kid_by_body[norm_body(sb)] if c not in used]
            assert cands
            used.add(cands[0])
            ordered_kids.append(cands[0])

        full_order = ordered_kids + [hmod]
        pos_map = {m: idx for idx, m in enumerate(full_order)}
        seen_fqn = {}
        priv_by_m = {}
        clean_by_m = {}
        for idx_m, m in enumerate(full_order):
            orig_imps = p_hold["imports"] if m == hmod else p_kids[m]["imports"]
            for dep in orig_imps:
                if dep in pos_map:
                    assert pos_map[dep] < idx_m
            mtxt = base_bytes[base_mods[m]].decode("utf-8")
            clean_by_m[m] = strip_comments_keep_lines(mtxt)
            mdecls = check_scope_balance_and_decls(mtxt, f"src/{m}.lean")
            priv_by_m[m] = {dn for is_p, _, _, dn in mdecls if is_p}
            for is_p, kind, nst, dn in mdecls:
                fqn = nst + (dn,)
                assert fqn not in seen_fqn
                seen_fqn[fqn] = (m, is_p, kind)
        for pm, pset in priv_by_m.items():
            for pdn in pset:
                pat = re.compile(rf"\b{re.escape(pdn)}\b")
                for om in full_order:
                    if om != pm:
                        assert not pat.search(clean_by_m[om])

    summary = (
        f"{short_sha} SOUND files={len(files)} hosts={len(hosts)} stubs={len(stubs)} "
        f"raw={new_raw - old_raw} r1={new_r1 - old_r1}"
    )
    return summary, {m: new_imps[m] for m in mod_new_sha}


def main() -> None:
    base_mods, base_bytes, base_imps = load_tree_sources(BASE)
    base_importers = defaultdict(set)
    for m, imps in base_imps.items():
        for imp in imps:
            base_importers[imp].add(m)
    base_ctl = reachable_mods(set(base_mods), base_imps)

    summaries = []
    combined_imps = dict(base_imps)
    touched = set()
    overlaps = 0
    for s, fsha in RA67_COMMITS:
        summ, patch = audit_commit(
            s, fsha, base_mods, base_bytes, base_imps, base_importers, base_ctl
        )
        summaries.append(summ)
        for m, imps in patch.items():
            if m in touched:
                overlaps += 1
            touched.add(m)
            combined_imps[m] = imps
    assert overlaps == 0
    check_dag_acyclicity(combined_imps, "RA-67-union6")
    union_ctl = reachable_mods(set(base_mods), combined_imps)
    live_delta = len(union_ctl) - len(base_ctl)
    assert live_delta == -1311

    print(" ; ".join(summaries[:3]))
    print(" ; ".join(summaries[3:]) + f" ; union6 overlaps={overlaps} cycles=0 live_delta={live_delta}")


if __name__ == "__main__":
    main()
