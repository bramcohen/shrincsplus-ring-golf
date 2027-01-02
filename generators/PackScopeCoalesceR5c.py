#!/usr/bin/env python3
"""R5c: Tokenizer-guarded, 100%-sound scope coalescing & common-open hoisting.

Operates on emitted pack files (before R5 open-compact and R5b lemma rewrite):
  1. Parses top-level scope tree (`section`, `noncomputable section`, named
     `section Foo`, `namespace A.B.C` desugared into nested segments, `mutual`).
     Any file with unbalanced/unrecognized scope structure or `... in` before a
     scope header is safely left untouched.
  2. Pass A (unwrap): eliminates redundant `section` wrappers around a single
     `namespace`, `section`, or `noncomputable section` (all of which already
     create and pop their own scope in Lean 4).
  3. Pass B (namespace merge + common-prefix factoring): merges adjacent
     identical `namespace` segments (automatically factoring common dot prefixes
     like `A.B.X` + `A.B.Y` -> `namespace A.B; namespace X ...; namespace Y ...`).
     Every merged sibling retains full scope isolation (`section` / `noncomp` / `ns`).
  4. Pass C (common leading open & `noncomputable section` hoisting): across
     contiguous runs of sibling `section`/`noncomputable section` blocks at the
     same namespace depth, hoists:
       - their exact order-preserving common leading `open` prefix (never
         reordering relative opens),
       - strictly absolute global `open` lines (`open scoped <known>`,
         `open _root_.*`, or `open` whose every target is a known top-level
         namespace, never `hiding` or `... in`), and
       - a shared `noncomputable section` when every block in the run is
         noncomputable,
     only when net byte count strictly decreases.
  5. Pass D (clean-section unwrap): inside a `section`/`noncomp`/`ns`, removes
     redundant `section ... end` wrappers around blocks that contain no
     scope-modifying commands (`open`, `variable`, `universe`, `set_option`,
     `local`, `scoped`, `attribute`, `omit`, `include`, `notation`, etc.).
  6. Pass E (re-fuse): re-fuses single-child `namespace A { namespace B { ... } }`
     back into `namespace A.B { ... }`.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

_GEN_DIR = Path(__file__).resolve().parent
if str(_GEN_DIR) not in sys.path:
    sys.path.insert(0, str(_GEN_DIR))

import MinSyntaxR1 as MS1  # noqa: E402

_ABS_SCOPED_NAMES = frozenset({
    'Classical', 'ENNReal', 'NNReal', 'BigOperators', 'Matrix', 'Finset',
    'Pointwise', 'Polynomial', 'Real', 'Complex', 'Topology', 'Filter',
    'MeasureTheory', 'ProbabilityTheory', 'Nat', 'Int', 'Rat',
})

_ABS_TOP_NAMESPACES = frozenset({
    'ShrincsGolf', 'ShrincsGolf.Riscv', 'ShrincsGolfCandidate',
    'Finset', 'OracleComp', 'OracleSpec', 'OracleComp.EvalDist',
    'RiscvZkvm', 'RiscvZkvm.Rv64', 'Nat', 'List', 'Classical', 'BigOperators',
    'ENNReal', 'NNReal', 'BitVec', 'UInt64', 'UInt32', 'UInt8', 'ByteArray',
    'Array', 'String', 'Char', 'Bool', 'Int', 'Rat', 'Real', 'Option', 'Sum',
    'Prod', 'Subtype', 'Function', 'Set', 'Fintype', 'Equiv', 'Polynomial',
    'MvPolynomial', 'Matrix', 'ZMod', 'Fin', 'Vector',
})

_SCOPE_DIRTY_FIRST_TOKS = frozenset({
    'open', 'variable', 'variables', 'universe', 'universes', 'set_option',
    'local', 'scoped', 'attribute', 'omit', 'include', 'notation', 'macro',
    'syntax', 'infix', 'infixl', 'infixr', 'prefix', 'postfix', 'elab',
    'noncomputable', 'section', 'namespace', 'end',
})

_IDENT_DOT_RE = re.compile(r'^[A-Za-z_][A-Za-z0-9_.\']*(\.[A-Za-z_][A-Za-z0-9_.\']*)*$')


def is_hoistable_open(line: str) -> bool:
    if not line.startswith('open '):
        return False
    if ' in ' in line or line.endswith(' in'):
        return False
    if ' hiding ' in line:
        return False
    return True


def is_strict_abs_open(line: str) -> bool:
    """True iff `line` is an `open` (or section option) whose resolution is independent
    of any prior relative `open` in the current section."""
    if line in _HOISTABLE_SECTION_OPTS:
        return True
    if not is_hoistable_open(line):
        return False
    rest = line[5:].strip()
    if rest.startswith('scoped '):
        toks = rest[7:].split()
        return bool(toks) and all(t in _ABS_SCOPED_NAMES or t.startswith('_root_.') for t in toks)
    # Strip trailing `(id1 id2 ...)` or `renaming ...`
    head = rest
    for sep in ('(', ' renaming '):
        if sep in head:
            head = head.split(sep, 1)[0].strip()
    toks = head.split()
    if not toks:
        return False
    for t in toks:
        if t.startswith('_root_.'):
            continue
        if t in _ABS_TOP_NAMESPACES:
            continue
        root = t.split('.', 1)[0]
        if root in ('ShrincsGolf', 'ShrincsGolfCandidate', 'RiscvZkvm', 'OracleComp'):
            continue
        return False
    return True


def _parse_pack(src: str):
    """Tokenizer-safe scope tree parser. Returns root children list or None."""
    lines = src.splitlines()
    toks = MS1.tokenize_lean(src)
    line_idx = 0
    first_tok_col0: dict[int, str] = {}
    at_bol = True
    for tk, tv in toks:
        if tk == 'nl':
            line_idx += 1
            at_bol = True
            continue
        if at_bol:
            if tk == 'ident':
                first_tok_col0[line_idx] = tv
            at_bol = False

    # Guard: if any scope header is immediately preceded by `... in`, bail out safely.
    for i in range(1, len(lines)):
        kw = first_tok_col0.get(i)
        if kw in ('section', 'namespace') or (kw == 'noncomputable' and lines[i].strip() == 'noncomputable section'):
            prev = lines[i - 1].rstrip()
            if prev.endswith(' in') or prev == 'in':
                return None

    stack: list[tuple[str, str | None, list]] = [('root', None, [])]
    for i, l in enumerate(lines):
        kw = first_tok_col0.get(i)
        s = l.strip()
        if kw == 'section':
            if s == 'section':
                stack.append(('section', None, []))
                continue
            if s.startswith('section ') and ' ' not in s[8:].strip():
                stack.append(('named_sec', s[8:].strip(), []))
                continue
            return None
        if kw == 'noncomputable' and s == 'noncomputable section':
            stack.append(('noncomp', None, []))
            continue
        if kw == 'namespace':
            if s.startswith('namespace ') and ' ' not in s[10:].strip():
                nm = s[10:].strip()
                if nm.startswith('_root_') or not _IDENT_DOT_RE.match(nm):
                    return None
                for seg in nm.split('.'):
                    stack.append(('ns', seg, []))
                continue
            return None
        if kw == 'mutual' and s == 'mutual':
            stack.append(('mutual', None, []))
            continue
        if kw == 'end':
            if s == 'end':
                if len(stack) <= 1 or stack[-1][0] not in ('section', 'noncomp', 'mutual'):
                    return None
                node = stack.pop()
                stack[-1][2].append(node)
                continue
            if s.startswith('end ') and ' ' not in s[4:].strip():
                en = s[4:].strip()
                if len(stack) > 1 and stack[-1][0] == 'named_sec' and stack[-1][1] == en:
                    node = stack.pop()
                    stack[-1][2].append(node)
                    continue
                segs = en.split('.')
                if len(stack) - 1 < len(segs):
                    return None
                for seg in reversed(segs):
                    if stack[-1][0] != 'ns' or stack[-1][1] != seg:
                        return None
                    node = stack.pop()
                    stack[-1][2].append(node)
                continue
            return None
        stack[-1][2].append(('line', l, kw))
    if len(stack) != 1:
        return None
    return stack[0][2]


def _unwrap_redundant_sections(nodes):
    out = []
    for n in nodes:
        kind = n[0]
        if kind in ('line', 'mutual'):
            out.append(n)
            continue
        ch = _unwrap_redundant_sections(n[2])
        if kind == 'section' and len(ch) == 1 and ch[0][0] in ('ns', 'section', 'noncomp'):
            out.append(ch[0])
        else:
            out.append((kind, n[1], ch))
    return out


def _merge_adjacent_ns(nodes):
    rec = []
    for n in nodes:
        if n[0] in ('line', 'mutual'):
            rec.append(n)
        else:
            rec.append((n[0], n[1], _merge_adjacent_ns(n[2])))
    merged = []
    i = 0
    while i < len(rec):
        if rec[i][0] == 'ns':
            ns = rec[i][1]
            j = i + 1
            while j < len(rec) and rec[j][0] == 'ns' and rec[j][1] == ns:
                j += 1
            if j - i >= 2:
                sec_children = []
                for k in range(i, j):
                    ck = rec[k][2]
                    if len(ck) == 1 and ck[0][0] in ('section', 'noncomp', 'ns'):
                        sec_children.append(ck[0])
                    else:
                        sec_children.append(('section', None, ck))
                merged.append(('ns', ns, _merge_adjacent_ns(sec_children)))
            else:
                merged.append(rec[i])
            i = j
        else:
            merged.append(rec[i])
            i += 1
    return merged


_HOISTABLE_SECTION_OPTS = frozenset({
    'set_option autoImplicit false',
    'set_option backward.isDefEq.respectTransparency false',
})


def _split_plain_open(line: str) -> list[str]:
    """If `line` is a plain multi-target `open A B C` (no scoped/hiding/renaming/parens/in),
    split into `['open A', 'open B', 'open C']` so common prefixes hoist cleanly."""
    if not is_hoistable_open(line):
        return [line]
    rest = line[5:].strip()
    if rest.startswith('scoped ') or '(' in rest or ' renaming ' in rest:
        return [line]
    toks = rest.split()
    if len(toks) <= 1:
        return [line]
    return ['open ' + t for t in toks]


_DECL_NAME_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*'
    r'(?:def|theorem|lemma|abbrev|structure|class|inductive|coinductive|opaque|instance)\s+'
    r'((?:«[^»]*»|[A-Za-z_][A-Za-z0-9_\']*)(?:\.(?:«[^»]*»|[A-Za-z_][A-Za-z0-9_\']*))*)'
)
_NAME_SEG_RE = re.compile(r'«[^»]*»|[A-Za-z_][A-Za-z0-9_\']*')


def _extract_name_segs(raw: str) -> list[str]:
    return [seg[1:-1] if seg.startswith('«') and seg.endswith('»') else seg
            for seg in _NAME_SEG_RE.findall(raw)]


def _open_nonroot_roots(line: str) -> set[str]:
    """Return the set of non-`_root_.` leading namespace segments referenced by `open`."""
    if not line.startswith('open '):
        return set()
    rest = line[5:].strip()
    if rest.startswith('scoped '):
        rest = rest[7:].strip()
    for sep in ('(', ' renaming ', ' hiding '):
        if sep in rest:
            rest = rest.split(sep, 1)[0].strip()
    roots: set[str] = set()
    for tok in rest.split():
        if not tok.startswith('_root_.'):
            segs = _extract_name_segs(tok)
            if segs:
                roots.add(segs[0])
    return roots


def _created_ns_roots(nodes) -> set[str]:
    """Over-approximate every namespace segment that declarations inside `nodes`
    could create (any `namespace`, `structure`, `inductive`, `class`, `def`, etc.,
    including «...» quoted identifiers)."""
    out: set[str] = set()
    for n in nodes:
        if n[0] == 'ns':
            out.update(_extract_name_segs(n[1]))
            out.update(_created_ns_roots(n[2]))
        elif n[0] == 'line':
            s = n[1].lstrip()
            if m := _DECL_NAME_RE.match(s):
                out.update(_extract_name_segs(m.group(1)))
            elif s.startswith('namespace '):
                out.update(_extract_name_segs(s[10:].strip()))
        elif n[0] != 'mutual':
            out.update(_created_ns_roots(n[2]))
    return out
def _split_leading_opens(children):
    opens = []
    idx = 0
    while idx < len(children) and children[idx][0] == 'line':
        ln = children[idx][1]
        if is_hoistable_open(ln):
            opens.extend(_split_plain_open(ln))
            idx += 1
        elif ln in _HOISTABLE_SECTION_OPTS:
            opens.append(ln)
            idx += 1
        else:
            break
    has_noncomp = False
    if idx == len(children) - 1 and children[idx][0] == 'noncomp':
        has_noncomp = True
        inner = children[idx][2]
        j = 0
        while j < len(inner) and inner[j][0] == 'line':
            ln = inner[j][1]
            if is_hoistable_open(ln):
                opens.extend(_split_plain_open(ln))
                j += 1
            elif ln in _HOISTABLE_SECTION_OPTS:
                opens.append(ln)
                j += 1
            else:
                break
        rest = inner[j:]
    else:
        rest = children[idx:]
    return opens, has_noncomp, rest


def _hoist_common_opens_and_noncomp(nodes):
    rec = []
    for n in nodes:
        if n[0] in ('line', 'mutual'):
            rec.append(n)
        else:
            rec.append((n[0], n[1], _hoist_common_opens_and_noncomp(n[2])))

    def as_sec(n):
        if n[0] == 'section':
            return _split_leading_opens(n[2])
        if n[0] == 'noncomp':
            opens = []
            ch = n[2]
            j = 0
            while j < len(ch) and ch[j][0] == 'line' and is_hoistable_open(ch[j][1]):
                opens.extend(_split_plain_open(ch[j][1]))
                j += 1
            return opens, True, ch[j:]
        return None

    def build_sec(opens, has_nc, rest):
        body = [('line', o, 'set_option' if o.startswith('set_option ') else 'open') for o in opens] + rest
        if has_nc:
            return ('noncomp', None, body)
        return ('section', None, body)

    out = []
    i = 0
    while i < len(rec):
        si = as_sec(rec[i])
        if si is None:
            out.append(rec[i])
            i += 1
            continue
        j = i + 1
        run = [si]
        while j < len(rec):
            sj = as_sec(rec[j])
            if sj is None:
                break
            run.append(sj)
            j += 1
        k = 0
        while k < len(run):
            best_save = 0
            best_r = k + 1
            best_pref: list[str] = []
            best_abs: list[str] = []
            best_nc = False
            cur_pref = list(run[k][0])
            cur_abs = [o for o in run[k][0] if is_strict_abs_open(o)]
            cur_nc = run[k][1]
            created_before: set[str] = set()
            for r in range(k + 2, len(run) + 1):
                # v13: never hoist a non-`_root_.` open across an earlier section that
                # creates a namespace/decl matching any of its target roots (e.g. `ScopeProbe.Nat`).
                created_before |= _created_ns_roots(run[r - 2][2])
                ops_r, nc_r, _ = run[r - 1]
                m = 0
                while m < len(cur_pref) and m < len(ops_r) and cur_pref[m] == ops_r[m]:
                    if _open_nonroot_roots(cur_pref[m]) & created_before:
                        break
                    m += 1
                cur_pref = cur_pref[:m]
                ops_r_set = set(ops_r)
                cur_abs = [
                    o for o in cur_abs
                    if o in ops_r_set and not (_open_nonroot_roots(o) & created_before)
                ]
                cur_nc = cur_nc and nc_r
                pref_set = set(cur_pref)
                extra_abs = [o for o in cur_abs if o not in pref_set]
                if not cur_pref and not extra_abs and not cur_nc:
                    break
                cnt = r - k
                hoisted = cur_pref + extra_abs
                open_save = (cnt - 1) * sum(len(o) + 1 for o in hoisted)
                nc_delta = (14 * cnt - 26) if cur_nc else -12
                save = open_save + nc_delta
                if save > best_save:
                    best_save = save
                    best_r = r
                    best_pref = list(cur_pref)
                    best_abs = list(extra_abs)
                    best_nc = cur_nc
            if best_save > 0:
                inner_secs = []
                plen = len(best_pref)
                abs_set = set(best_abs)
                for t in range(k, best_r):
                    ops_t, nc_t, rest_t = run[t]
                    rem_ops = [o for o in ops_t[plen:] if o not in abs_set]
                    inner_secs.append(build_sec(rem_ops, nc_t and not best_nc, rest_t))
                inner_secs = _hoist_common_opens_and_noncomp(inner_secs)
                wrapper_body = [('line', o, 'set_option' if o.startswith('set_option ') else 'open') for o in (best_pref + best_abs)] + inner_secs
                if best_nc:
                    out.append(('noncomp', None, wrapper_body))
                else:
                    out.append(('section', None, wrapper_body))
                k = best_r
            else:
                out.append(build_sec(*run[k]))
                k += 1
        i = j
    return out


_INDENTED_SCOPE_DIRTY_RE = re.compile(
    r'^(?:open|variable|variables|universe|universes|set_option|local|scoped|'
    r'attribute|omit|include|notation|macro|syntax|infix|infixl|infixr|prefix|postfix|elab)\b'
)


def _is_clean_section_body(children) -> bool:
    """True iff `children` contains no direct scope-modifying lines (including
    indented `include`/`omit`/`variable` or `@[local/scoped ...]` attributes)."""
    for c in children:
        if c[0] == 'line':
            s = c[1].strip()
            if not s:
                continue
            # v13: any `@[...]` attribute (e.g. `@[local instance]`, `@[scoped simp]`) is scope-sensitive
            if '@[' in s:
                return False
            kw = c[2]
            if kw in _SCOPE_DIRTY_FIRST_TOKS:
                if kw == 'noncomputable':
                    continue
                if kw in ('set_option', 'open') and (s.endswith(' in') or ' in ' in s):
                    continue
                return False
            # Also catch indented scope-modifying commands (e.g. indented `include h`)
            if _INDENTED_SCOPE_DIRTY_RE.match(s):
                if (s.startswith('set_option ') or s.startswith('open ')) and (s.endswith(' in') or ' in ' in s):
                    continue
                return False
    return True


def _unwrap_clean_sections(nodes, is_root: bool = True):
    """Pass D: inside any scope (or even at root), a `section` with no
    scope-modifying commands does not need `section ... end`."""
    out = []
    for n in nodes:
        if n[0] in ('line', 'mutual'):
            out.append(n)
            continue
        ch = _unwrap_clean_sections(n[2], is_root=False)
        if n[0] == 'section' and _is_clean_section_body(ch):
            out.extend(ch)
        else:
            out.append((n[0], n[1], ch))
    return out


def _fuse_ns(nodes):
    out = []
    for n in nodes:
        if n[0] in ('line', 'mutual'):
            out.append(n)
        elif n[0] == 'ns':
            ch = _fuse_ns(n[2])
            name = n[1]
            while len(ch) == 1 and ch[0][0] == 'ns':
                name = name + '.' + ch[0][1]
                ch = ch[0][2]
            out.append(('ns', name, ch))
        else:
            out.append((n[0], n[1], _fuse_ns(n[2])))
    return out


def _is_plain_open_line(l: str) -> bool:
    if not l.startswith('open '):
        return False
    rest = l[5:].strip()
    if not rest or rest.startswith('scoped ') or '(' in rest or ' renaming ' in rest or ' hiding ' in rest or ' in ' in l or l.endswith(' in'):
        return False
    return True


def _render(nodes) -> str:
    lines: list[str] = []

    def emit(ns):
        for n in ns:
            k = n[0]
            if k == 'line':
                l = n[1]
                if lines and _is_plain_open_line(lines[-1]) and _is_plain_open_line(l):
                    lines[-1] = lines[-1] + ' ' + l[5:].strip()
                else:
                    lines.append(l)
            elif k == 'section':
                lines.append('section')
                emit(n[2])
                lines.append('end')
            elif k == 'noncomp':
                lines.append('noncomputable section')
                emit(n[2])
                lines.append('end')
            elif k == 'named_sec':
                lines.append('section ' + n[1])
                emit(n[2])
                lines.append('end ' + n[1])
            elif k == 'mutual':
                lines.append('mutual')
                emit(n[2])
                lines.append('end')
            elif k == 'ns':
                lines.append('namespace ' + n[1])
                emit(n[2])
                lines.append('end ' + n[1])

    emit(nodes)
    return '\n'.join(lines) + '\n'


_OMIT_INCLUDE_RE = re.compile(r'^(?:omit|include)\b')


def _has_omit_or_include(nodes) -> bool:
    for n in nodes:
        if n[0] == 'line':
            if n[2] in ('omit', 'include') or _OMIT_INCLUDE_RE.match(n[1].strip()):
                return True
        elif n[0] != 'mutual':
            if _has_omit_or_include(n[2]):
                return True
    return False


def _split_leading_vars(children):
    """Extract leading `variable ...` blocks (with any indented continuation lines)
    from a section body that has no leading `open` lines."""
    vars_blocks = []
    idx = 0
    while idx < len(children) and children[idx][0] == 'line' and children[idx][2] == 'variable':
        ln = children[idx][1]
        if ln.rstrip().endswith(' in') or ' in ' in ln:
            break
        blk = [children[idx]]
        j = idx + 1
        while j < len(children) and children[j][0] == 'line' and children[j][1][:1] in (' ', '\t'):
            blk.append(children[j])
            j += 1
        if any(c[1].rstrip().endswith(' in') for c in blk):
            break
        vars_blocks.append(tuple(c[1] for c in blk))
        idx = j
    return vars_blocks, children[idx:]


def _hoist_common_vars(nodes):
    """Pass C2 (v9): hoist identical leading `variable` blocks across contiguous
    sibling `section`s when no block in the run contains `omit` or `include`."""
    rec = []
    for n in nodes:
        if n[0] in ('line', 'mutual'):
            rec.append(n)
        else:
            rec.append((n[0], n[1], _hoist_common_vars(n[2])))
    out = []
    i = 0
    while i < len(rec):
        if rec[i][0] != 'section' or _has_omit_or_include(rec[i][2]):
            out.append(rec[i])
            i += 1
            continue
        v0, r0 = _split_leading_vars(rec[i][2])
        if not v0:
            out.append(rec[i])
            i += 1
            continue
        # Find maximal run of sibling `section`s with common leading variable blocks
        cur_v = list(v0)
        run = [(v0, r0)]
        best_save = 0
        best_len = 1
        best_v: list[tuple[str, ...]] = []
        j = i + 1
        while j < len(rec) and rec[j][0] == 'section' and not _has_omit_or_include(rec[j][2]):
            vj, rj = _split_leading_vars(rec[j][2])
            m = 0
            while m < len(cur_v) and m < len(vj) and cur_v[m] == vj[m]:
                m += 1
            if m == 0:
                break
            cur_v = cur_v[:m]
            run.append((vj, rj))
            vb = sum(len(l) + 1 for blk in cur_v for l in blk)
            sv = (len(run) - 1) * vb - 12
            if sv > best_save:
                best_save = sv
                best_len = len(run)
                best_v = list(cur_v)
            j += 1
        if best_save > 0:
            vlen = len(best_v)
            inner_secs = []
            for t in range(best_len):
                vt, rt = run[t]
                rem_v = [('line', l, 'variable' if li == 0 else None) for blk in vt[vlen:] for li, l in enumerate(blk)]
                inner_secs.append(('section', None, rem_v + rt))
            inner_secs = _hoist_common_vars(inner_secs)
            hoisted_lines = [('line', l, 'variable' if li == 0 else None) for blk in best_v for li, l in enumerate(blk)]
            out.append(('section', None, hoisted_lines + inner_secs))
            i += best_len
        else:
            out.append(rec[i])
            i += 1
    return out


def _coalesce_once(src: str) -> tuple[str, int]:
    tree = _parse_pack(src)
    if tree is None:
        return src, 0
    t = _unwrap_redundant_sections(tree)
    t = _merge_adjacent_ns(t)
    t = _unwrap_redundant_sections(t)
    t = _hoist_common_opens_and_noncomp(t)
    t = _unwrap_redundant_sections(t)
    t = _hoist_common_vars(t)
    t = _unwrap_redundant_sections(t)
    t = _unwrap_clean_sections(t)
    t = _fuse_ns(t)
    out = _render(t)
    b0 = len(src.encode('utf-8'))
    b1 = len(out.encode('utf-8'))
    if b1 < b0:
        return out, b0 - b1
    return src, 0


def coalesce(src: str) -> tuple[str, int]:
    """Coalesce scopes and hoist common opens/variables to a fixed point (max 5 passes).
    Returns (new_src, total_bytes_saved). Guaranteed never to increase size."""
    cur = src
    tot_sav = 0
    for _ in range(5):
        nxt, sav = _coalesce_once(cur)
        if sav <= 0:
            break
        cur = nxt
        tot_sav += sav
    return cur, tot_sav


def self_check() -> None:
    # 1. Nested namespace common-prefix factoring + open hoisting + clean-section unwrap
    s1 = (
        "section\n"
        "namespace A.B.C\n"
        "open Nat\n"
        "open scoped Classical\n"
        "def f := succ 0\n"
        "end A.B.C\n"
        "end\n"
        "section\n"
        "namespace A.B.C\n"
        "open Nat\n"
        "open scoped Classical\n"
        "def g := succ 1\n"
        "end A.B.C\n"
        "end\n"
    )
    out1, sav1 = coalesce(s1)
    assert sav1 > 0, f"expected savings on s1, got {sav1}"
    assert out1.count("namespace A.B.C") == 1, out1
    assert out1.count("open Nat") == 1, out1
    assert out1.count("open scoped Classical") == 1, out1
    assert "def f := succ 0" in out1 and "def g := succ 1" in out1, out1

    # 2. Variable isolation preserved
    s2 = (
        "namespace LongNs.SubNs\n"
        "open Nat\n"
        "open scoped Classical\n"
        "variable (a : Nat)\n"
        "def f := succ a\n"
        "end LongNs.SubNs\n"
        "namespace LongNs.SubNs\n"
        "open Nat\n"
        "open scoped Classical\n"
        "variable (b : Nat)\n"
        "def g := succ b\n"
        "end LongNs.SubNs\n"
    )
    out2, sav2 = coalesce(s2)
    assert sav2 > 0, (out2, sav2)
    assert out2.count("section\nvariable") == 2, out2

    # 3. Relative open NOT hoisted out of order
    assert not is_strict_abs_open("open Finset Contacts Paths")
    assert is_strict_abs_open("open scoped Classical ENNReal")
    assert is_strict_abs_open("open _root_.Alias29.Digest (Ticket)")

    # 4. `set_option ... in` before `section` safely bails out
    s4 = "set_option maxHeartbeats 0 in\nsection\ndef a := 1\nend\n"
    out4, sav4 = coalesce(s4)
    assert out4 == s4 and sav4 == 0, (out4, sav4)

    # 5. v13 regression: indented `include` keeps section isolated & blocks var hoisting
    s5 = (
        "namespace ScopeProbe.A\n"
        "variable (x : Nat)\n"
        "  include x\n"
        "def f := 1\n"
        "end ScopeProbe.A\n"
        "namespace ScopeProbe.A\n"
        "variable (x : Nat)\n"
        "def g := 2\n"
        "end ScopeProbe.A\n"
    )
    out5, _ = coalesce(s5)
    assert out5.count("variable (x : Nat)") == 2, out5

    # 6. v13 regression: `@[local instance]` is never unwrapped from its section
    s6 = (
        "namespace ScopeProbe.B\n"
        "section\n"
        "@[local instance] def inst1 : Inhabited Unit := ⟨()⟩\n"
        "end\n"
        "def g := 2\n"
        "end ScopeProbe.B\n"
    )
    out6, _ = coalesce(s6)
    assert "section\n@[local instance]" in out6, out6

    # 7. v13 regression: `open Nat` is NOT hoisted across a section that creates `Nat`
    s7 = (
        "namespace ScopeProbe.LongNameHere\n"
        "open Nat\n"
        "open scoped Classical\n"
        "namespace Nat\n"
        "def val := 1\n"
        "end Nat\n"
        "end ScopeProbe.LongNameHere\n"
        "namespace ScopeProbe.LongNameHere\n"
        "open Nat\n"
        "open scoped Classical\n"
        "def g := val\n"
        "end ScopeProbe.LongNameHere\n"
    )
    out7, _ = coalesce(s7)
    assert out7.count("open Nat") == 2, out7

    # 8. v14 regression: `inductive «Nat»` also blocks hoisting `open Nat`
    s8 = (
        "namespace ScopeProbe.QIdentHere\n"
        "open Nat\n"
        "open scoped Classical\n"
        "inductive «Nat» | z\n"
        "end ScopeProbe.QIdentHere\n"
        "namespace ScopeProbe.QIdentHere\n"
        "open Nat\n"
        "open scoped Classical\n"
        "def g := z\n"
        "end ScopeProbe.QIdentHere\n"
    )
    out8, _ = coalesce(s8)
    assert out8.count("open Nat") == 2, out8


if __name__ == '__main__':
    self_check()
    print('PackScopeCoalesceR5c self_check OK')
