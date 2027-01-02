#!/usr/bin/env python3
"""R1: Lexer-safe Lean 4 source minifier (comment/whitespace/delimiter tightening
+ project-internal identifier alpha-renaming) without macro/syntax/elab.

Preserves:
- All external / upstream symbols (ShrincsGolf.*, Mathlib.*, Std.*, Init.*, etc.)
- Any explicitly frozen public entrypoints (--keep-symbol / --keep-file)
- Structure fields, constructors, named arguments, dot projections, and syntax providers
"""
import argparse
from functools import lru_cache
import re
import shutil
import subprocess
from collections import Counter
from pathlib import Path

LEAN_KEYWORDS = frozenset({
    'GL', 'bif', 'mut', 'to',  # Short parser tokens in the pinned environment (#689).
    'import', 'module', 'prelude', 'private', 'protected', 'noncomputable', 'unsafe',
    'partial', 'meta', 'mutual', 'end', 'section', 'namespace', 'open', 'export',
    'universe', 'universes', 'variable', 'variables', 'attribute', 'local', 'scoped',
    'set_option', 'def', 'theorem', 'lemma', 'abbrev', 'opaque', 'axiom', 'constant',
    'instance', 'class', 'structure', 'inductive', 'coinductive', 'where', 'extends',
    'deriving', 'example', 'initialize', 'builtin_initialize', 'macro', 'macro_rules',
    'syntax', 'elab', 'elab_rules', 'notation', 'infix', 'infixl', 'infixr', 'prefix',
    'postfix', 'declare_syntax_cat', 'let', 'have', 'show', 'suffices', 'fun', 'match',
    'with', 'if', 'then', 'else', 'do', 'return', 'for', 'in', 'unless', 'try', 'catch',
    'finally', 'by', 'calc', 'at', 'from', 'as', 'using', 'generalizing', 'reverting',
    'renaming', 'hiding', 'only', 'true', 'false', 'Type', 'Prop', 'b85n', 'q_', 'Sort', 'Nat', 'Int',
    'Bool', 'String', 'Char', 'List', 'Array', 'Option', 'Unit', 'Empty', 'Prod', 'Sum',
    'Sigma', 'Subtype', 'Fin', 'BitVec', 'UInt8', 'UInt16', 'UInt32', 'UInt64', 'USize',
    'Decidable', 'DecidableEq', 'BEq', 'Hashable', 'Repr', 'ToString', 'Inhabited',
    'Nonempty', 'Fintype', 'Finset', 'Ord', 'LT', 'LE', 'Add', 'Sub', 'Mul', 'Div', 'Mod',
    'Pow', 'Neg', 'HAdd', 'HSub', 'HMul', 'HDiv', 'HMod', 'HPow', 'And', 'Or', 'Not',
    'Iff', 'Eq', 'Ne', 'Exists', 'True', 'False', 'rfl', 'trivial', 'decide', 'omega',
    'simp', 'simp_all', 'dsimp', 'rw', 'erw', 'exact', 'apply', 'refine', 'intro',
    'intros', 'cases', 'rcases', 'obtain', 'induction', 'constructor', 'use', 'exists',
    'split', 'split_ifs', 'by_cases', 'by_contra', 'contradiction', 'exfalso', 'absurd',
    'congr', 'funext', 'ext', 'ring', 'linarith', 'nlinarith', 'norm_num', 'positivity',
    'field_simp', 'push_neg', 'change', 'unfold', 'delta', 'subst', 'clear', 'revert',
    'rename_i', 'specialize', 'generalize', 'injection', 'injections', 'nomatch',
    'nofun', 'discriminate', 'all_goals', 'any_goals', 'first', 'repeat', 'try',
    'done', 'sorry', 'admit', 'kernel', 'eval', 'print', 'axioms', 'check',
    'reduce', 'whnf', '_root_',
    # Additional Lean 4 / Std / Mathlib tactics & tactic combinators
    'left', 'right', 'next', 'case', 'symm', 'trans', 'assumption', 'tauto',
    'itauto', 'aesop', 'grind', 'gcongr', 'conv', 'ac_rfl', 'abel', 'fin_cases',
    'interval_cases', 'simpa', 'simp_rw', 'rwa', 'rintro', 'swap', 'rotate_left',
    'rotate_right', 'pick_goal', 'skip', 'fail', 'wlog', 'choose', 'lift', 'set',
    'replace', 'inhabit', 'classical', 'contrapose', 'push_cast', 'norm_cast',
    'exact_mod_cast', 'zify', 'qify', 'rify', 'ring_nf', 'lia', 'haveI', 'letI',
    'focus', 'on_goal', 'trace', 'guard_target', 'guard_hyp', 'beta_reduce',
    'eta_reduce', 'linear_combination', 'polyrith', 'nontriviality', 'peel',
    'filter_upwards', 'measurability', 'fun_prop', 'continuity', 'bound', 'mono',
    'convert', 'congr_arg', 'refine_lift', 'apply_fun', 'rcases', 'rfl',
})

IDENT_START = re.compile(r'[A-Za-z_]')
IDENT_CONT = re.compile(r"[A-Za-z0-9_']")
NUM_RE = re.compile(r'0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|[0-9][0-9_]*')
DECL_RE = re.compile(
    r'^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*'
    r'(def|theorem|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_\'.]*)'
)
STRUCT_OR_IND_RE = re.compile(
    r'^(?:(?:private|protected|noncomputable|unsafe)\s+)*'
    r'(structure|class|inductive|coinductive)\s+([A-Za-z_][A-Za-z0-9_\'.]*)'
)
SYNTAX_RE = re.compile(
    r'^(?:(?:local|scoped)\s+)?(?:macro|macro_rules|syntax|elab|elab_rules|notation|'
    r'infix|infixl|infixr|prefix|postfix|declare_syntax_cat)\b'
)


def tokenize_lean(src: str):
    """Exact Lean 4 lexer splitting into (kind, text) tokens.
    Kinds: 'ws', 'nl', 'comment', 'str', 'char', 'qident', 'num', 'ident', 'op'.
    """
    tokens = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c == '\n':
            tokens.append(('nl', '\n'))
            i += 1
        elif c in ' \t\r':
            j = i + 1
            while j < n and src[j] in ' \t\r':
                j += 1
            tokens.append(('ws', src[i:j]))
            i = j
        elif c == '-' and i + 1 < n and src[i + 1] == '-':
            j = src.find('\n', i + 2)
            if j == -1:
                j = n
            tokens.append(('comment', src[i:j]))
            i = j
        elif c == '/' and i + 1 < n and src[i + 1] == '-':
            depth, j = 1, i + 2
            while j < n and depth > 0:
                if src[j] == '/' and j + 1 < n and src[j + 1] == '-':
                    depth += 1
                    j += 2
                elif src[j] == '-' and j + 1 < n and src[j + 1] == '/':
                    depth -= 1
                    j += 2
                else:
                    j += 1
            tokens.append(('comment', src[i:j]))
            i = j
        elif c == '"':
            j = i + 1
            while j < n:
                if src[j] == '\\':
                    j += 2
                elif src[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            tokens.append(('str', src[i:j]))
            i = j
        elif c == "'" and i + 1 < n and (
            (src[i + 1] == '\\' and i + 3 < n) or (i + 2 < n and src[i + 2] == "'")
        ):
            # Char literal (distinguished from prime suffix on identifiers)
            prev_k = tokens[-1][0] if tokens else None
            if prev_k != 'ident':
                if src[i + 1] == '\\':
                    j = i + 2
                    while j < n and src[j] != "'":
                        j += 1
                    j = min(n, j + 1)
                else:
                    j = i + 3
                tokens.append(('char', src[i:j]))
                i = j
                continue
            tokens.append(('op', "'"))
            i += 1
        elif c == '«':
            j = src.find('»', i + 1)
            j = n if j == -1 else j + 1
            tokens.append(('qident', src[i:j]))
            i = j
        elif '0' <= c <= '9':
            m = NUM_RE.match(src, i)
            tokens.append(('num', m.group(0)))
            i = m.end()
        elif IDENT_START.match(c):
            j = i + 1
            while j < n and IDENT_CONT.match(src[j]):
                j += 1
            tokens.append(('ident', src[i:j]))
            i = j
        elif src.startswith(('<<<', '>>>', '&&&', '|||', '<;>', '<$>', '<*>', '>>=', '=<<', '<|>'), i):
            tokens.append(('op', src[i:i + 3]))
            i += 3
        elif src.startswith((':=', '=>', '&&', '||', '==', '++', '::', '<=', '>=', '<|', '|>', '->', '<-', '<>', '!=', '//', '/\\', '\\/', '<<', '>>'), i):
            tokens.append(('op', src[i:i + 2]))
            i += 2
        else:
            tokens.append(('op', c))
            i += 1
    return tokens


def short_name_gen(used: set[str]):
    """Generate short valid Lean identifiers: 2-char (a0..zZ, 1612) then 3-char (a00..zZZ, 99944)."""
    lowers = 'zqwyvxkjfhgbdpcmnrlstaeiou'
    alphabet = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    for p in lowers:
        for ch in alphabet:
            cand = p + ch
            if cand not in used and cand not in LEAN_KEYWORDS and 'IO' not in cand:
                used.add(cand)
                yield cand
    for p in lowers:
        for c1 in alphabet:
            for c2 in alphabet:
                cand = p + c1 + c2
                if cand not in used and cand not in LEAN_KEYWORDS and 'IO' not in cand:
                    used.add(cand)
                    yield cand


EXTERNAL_NS = frozenset({
    'ShrincsGolf', 'ShrincsGolfCandidate', 'Mathlib', 'Std', 'Init', 'Lean',
    'Batteries', 'Aesop', 'Qq', 'VCVio', 'RiscvZkvm', 'Alias29', 'U2752',
    'Finset', 'Classical', 'BigOperators', 'ENNReal', 'OracleComp', 'OracleSpec',
    'Riscv', 'EvalDist', 'List', 'Nat', 'Int', 'Array', 'String', 'Option',
    'Subtype', 'Fin', 'BitVec', 'Function', 'Set', 'Prod', 'Bool', 'Char',
    'UInt8', 'UInt32', 'UInt64', 'Rat', 'Real', 'Complex', 'PMF', 'MeasureTheory',
    'Base85Codec2752', 'scoped', 'section',
})


def short_ns_gen(used: set[str]):
    """Yield short Uppercase-start identifiers (A0..Z9, Aa..Zz, ...) not in `used`."""
    uppers = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'
    rest = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    for u in uppers:
        for r in rest:
            cand = u + r
            if cand not in used and cand not in LEAN_KEYWORDS and 'IO' not in cand:
                used.add(cand)
                yield cand
    for u in uppers:
        for r1 in rest:
            for r2 in rest:
                cand = u + r1 + r2
                if cand not in used and cand not in LEAN_KEYWORDS and 'IO' not in cand:
                    used.add(cand)
                    yield cand


_EXT_DECL_RE = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*'
    r'(?:def|theorem|lemma|abbrev|structure|class|inductive|coinductive|opaque|axiom|instance|alias)\s+'
    r'((?:«[^»]*»|[A-Za-z_][A-Za-z0-9_\']*)(?:\.(?:«[^»]*»|[A-Za-z_][A-Za-z0-9_\']*))*)',
    re.M,
)
_EXT_CTOR_RE = re.compile(r'^\s*\|\s*(«[^»]*»|[A-Za-z_][A-Za-z0-9_\']*)(?:\s*[:(]|\s*$)', re.M)
_EXT_EXPORT_RE = re.compile(r'^\s*export\s+\S+\s*\(([^)]+)\)', re.M)


def _find_lean_src_dir() -> Path | None:
    lean_bin = shutil.which('lean')
    if lean_bin:
        try:
            prefix = Path(subprocess.check_output([lean_bin, '--print-prefix'], text=True, timeout=10).strip())
            src_dir = prefix / 'src' / 'lean'
            if src_dir.is_dir():
                return src_dir
        except Exception:
            pass
    elan_tc = Path.home() / '.elan' / 'toolchains'
    if elan_tc.is_dir():
        for tc in sorted(elan_tc.iterdir(), reverse=True):
            src_dir = tc / 'src' / 'lean'
            if src_dir.is_dir():
                return src_dir
    return None


@lru_cache(maxsize=8)
def _scan_dir_decl_leaves(root_dir: str) -> frozenset[str]:
    leaves: set[str] = set()
    p = Path(root_dir)
    if not p.is_dir():
        return frozenset()
    for f in p.rglob('*.lean'):
        try:
            txt = f.read_text(encoding='utf-8', errors='ignore')
        except OSError:
            continue
        for m in _EXT_DECL_RE.finditer(txt):
            leaf = m.group(1).rsplit('.', 1)[-1]
            if leaf.startswith('«') and leaf.endswith('»'):
                leaf = leaf[1:-1]
            leaves.add(leaf)
        for m in _EXT_CTOR_RE.finditer(txt):
            leaf = m.group(1)
            if leaf.startswith('«') and leaf.endswith('»'):
                leaf = leaf[1:-1]
            leaves.add(leaf)
        for m in _EXT_EXPORT_RE.finditer(txt):
            for tok in m.group(1).split():
                leaf = tok.rsplit('.', 1)[-1]
                if leaf.startswith('«') and leaf.endswith('»'):
                    leaf = leaf[1:-1]
                if leaf:
                    leaves.add(leaf)
    return frozenset(leaves)


def _collect_external_decl_leaves(files: dict[str, str]) -> set[str]:
    """Conservatively collect declaration leaf names from Init/Std/Lean and any
    imported external packages present in `.lake/packages`."""
    ext_leaves: set[str] = set()
    lean_src = _find_lean_src_dir()
    if lean_src is not None:
        ext_leaves.update(_scan_dir_decl_leaves(str(lean_src)))

    # Collect top-level external module roots imported by `files`
    ext_roots: set[str] = set()
    for src in files.values():
        for raw_line in src.splitlines():
            s = raw_line.strip()
            if s.startswith('import '):
                for mod in s[7:].split():
                    if mod not in files:
                        ext_roots.add(mod.split('.', 1)[0])

    if ext_roots:
        # Locate `.lake/packages` walking up from script dir and cwd
        seen_pkg_dirs: set[Path] = set()
        for start in (Path(__file__).resolve().parent, Path.cwd()):
            for anc in (start, *start.parents):
                pkg_dir = anc / '.lake' / 'packages'
                if pkg_dir.is_dir() and pkg_dir not in seen_pkg_dirs:
                    seen_pkg_dirs.add(pkg_dir)
                    for pkg in pkg_dir.iterdir():
                        if not pkg.is_dir():
                            continue
                        for root in ext_roots:
                            cand = pkg / root
                            if cand.is_dir():
                                ext_leaves.update(_scan_dir_decl_leaves(str(cand)))
                            cand_file = pkg / f'{root}.lean'
                            if cand_file.is_file():
                                ext_leaves.update(_scan_dir_decl_leaves(str(pkg)))
    return ext_leaves


def collect_rename_map(
    files: dict[str, str],
    frozen_symbols: set[str],
    frozen_files: set[str],
    min_len: int = 3,
    rename_namespaces: bool = True,
) -> dict[str, str]:
    """Build a safe global leaf-identifier + internal-namespace rename map."""
    candidates = set()
    ns_candidates = set()
    decl_names = set()
    forbidden = set(LEAN_KEYWORDS) | set(frozen_symbols) | _collect_external_decl_leaves(files)
    all_idents = Counter()
    used_idents = set()

    for mod, src in files.items():
        toks = tokenize_lean(src)
        for k, t in toks:
            if k == 'ident':
                all_idents[t] += 1
                used_idents.add(t)
            elif k == 'qident':
                # v13/v14: reserve every identifier segment inside any «...» quoted ident
                # in both `forbidden` and `used_idents` so no rename collides with «z0».
                inner = t[1:-1] if t.startswith('«') and t.endswith('»') else t
                forbidden.add(inner)
                used_idents.add(inner)
                for seg in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", inner):
                    forbidden.add(seg)
                    used_idents.add(seg)

        # Scan lines for declarations & forbidden contexts
        for raw_line in src.splitlines():
            s = raw_line.strip()
            if not s or s.startswith('--'):
                continue
            if s.startswith('#print axioms'):
                parts = s.split()
                for p in parts[2:]:
                    for seg in p.split('.'):
                        forbidden.add(seg)
                continue
            if SYNTAX_RE.match(s):
                for m in re.finditer(r'[A-Za-z_][A-Za-z0-9_\']*', s):
                    forbidden.add(m.group(0))
                continue
            if m := STRUCT_OR_IND_RE.match(s):
                for seg in m.group(2).split('.'):
                    forbidden.add(seg)
                    decl_names.add(seg)
                continue
            if s.startswith('namespace '):
                ns_path = s.split()[1]
                for seg in ns_path.split('.'):
                    if mod in frozen_files:
                        forbidden.add(seg)
                    elif len(seg) >= 4 and seg[0].isupper() and seg not in EXTERNAL_NS:
                        ns_candidates.add(seg)
                continue
            if mod not in frozen_files:
                if m := DECL_RE.match(s):
                    decl_name = m.group(2)
                    for seg in decl_name.split('.'):
                        decl_names.add(seg)
                    if '.' not in decl_name and len(decl_name) >= min_len:
                        candidates.add(decl_name)
            else:
                if m := DECL_RE.match(s):
                    for seg in m.group(2).split('.'):
                        forbidden.add(seg)
                        decl_names.add(seg)

        non_ws = [(k, t) for k, t in toks if k not in ('ws', 'nl', 'comment')]
        for idx, (k, t) in enumerate(non_ws):
            if k != 'ident':
                continue
            prev_k, prev_t = non_ws[idx - 1] if idx > 0 else (None, '')
            next_k, next_t = non_ws[idx + 1] if idx + 1 < len(non_ws) else (None, '')
            if next_t == ':=' and prev_t not in ('def', 'theorem', 'lemma', 'abbrev'):
                forbidden.add(t)
            if prev_t == '.':
                pp_k, pp_t = non_ws[idx - 2] if idx >= 2 else (None, '')
                if not (pp_k == 'ident' and pp_t[0].isupper()):
                    forbidden.add(t)
            if prev_t in ('(', '{', '[', 'fun', '∀', '∃', 'let', 'have', 'intro', 'intros', 'rcases', 'obtain') and next_t in (':', ',', '=>', '↦', ':=', ')', '}'):
                forbidden.add(t)
            if prev_t == 'attribute':
                forbidden.add(t)
            if prev_t == 'import':
                forbidden.add(t)

    mod_stems = {seg for mod in files for seg in mod.split('.')}

    eligible = sorted(
        (c for c in candidates if c not in forbidden and all_idents[c] >= 2),
        key=lambda c: (-(all_idents[c] * (len(c) - 2)), c),
    )
    # v11: also rename single-occurrence long declarations (len >= 5) after all >=2 decls
    single_eligible = sorted(
        (c for c in candidates if c not in forbidden and c not in mod_stems and all_idents[c] == 1 and len(c) >= 5),
        key=lambda c: (-len(c), c),
    )
    gen = short_name_gen(used_idents)
    rmap = {c: next(gen) for c in eligible}
    for c in single_eligible:
        rmap[c] = next(gen)

    if rename_namespaces:
        ns_eligible = sorted(
            (c for c in ns_candidates
             if c not in forbidden and c not in decl_names and c not in EXTERNAL_NS
             and c not in mod_stems and c not in rmap and all_idents[c] >= 2),
            key=lambda c: (-(all_idents[c] * (len(c) - 2)), c),
        )
        ns_gen = short_ns_gen(used_idents)
        for c in ns_eligible:
            rmap[c] = next(ns_gen)
    return rmap


SAFE_BEFORE_ASSIGN = frozenset({'ident', 'num', 'qident', 'str', 'char'})
UNICODE_ATOM = frozenset('ℕℚℝℤℂαβγδεζηθικλμνξοπρστυφχψωΓΔΘΛΞΠΣΦΨΩ')
SAFE_CLOSE = frozenset({')', ']', '}', '⟩'})
SAFE_OPEN = frozenset({'(', '[', '⟨'})
NO_SPACE_BEFORE = frozenset({')', ']', '⟩', ',', ';'})
NO_SPACE_AFTER = frozenset({'(', '[', '⟨', ','})
SAFE_BINOP = frozenset({
    '=', '≠', '≤', '≥', '∧', '∨', '↔', '→', '↦', '=>', '∈', '⊆',
    '+', '*', '<', '>', '/', '×',
    '&&', '||', '==', '++', '::', '<<<', '>>>', '&&&', '|||',
})

# Characters that, immediately following an operator token, extend it into a
# longer Mathlib/Lean token (from #689 g6elm/pack-syntax).
TOKEN_CONTINUATIONS = {
    '≤': 'imsᵐᵥᶠ₀₁',
    '=': 'ᵐᵥᶠₐₛ',
    '→': '[gorᴬᴸᵃᵈᵐ₀₁ₐₑₒₗₘₙₚₛₜ𝒄',
    '∧': 'ₑ',
    '+': 'ᵥ',
    '++': 'ₛ',
    '⟨': '_',
}
TOKEN_SUFFIXES = {'Category*', 'Sort*', 'Type*', 'ℕ+', 'ℝ*'}


def would_join_token(left: str, right: str, following: str = '') -> bool:
    if not left or not right:
        return False
    if right[0] in TOKEN_CONTINUATIONS.get(left, ''):
        return True
    if left == '=' and right in ('o', 'O', 'Θ'):
        return following == '['
    if left == '→':
        if right.startswith(('Co', 'CO', 'bᵢ', 'qᵢ')):
            return True
        if right in ('b', 'q'):
            return following == 'ᵢ'
        if right in ('L', 'SL') and following in ('⋆', 'ₚ'):
            return True
        return right in ('A', 'L', 'SL', 'SWOT', 'WOT') and following == '['
    if left == '[' and right.startswith(('MOD', 'PMOD', 'SMOD', 'ZMOD')):
        return True
    return right in ('*', '+') and left + right in TOKEN_SUFFIXES


def _tok_width(t: str) -> int:
    return sum(2 if ch == '\t' else 1 for ch in t)


def _line_indent(line: list[tuple[str, str]]) -> int:
    ind = 0
    for k, t in line:
        if k == 'ws':
            ind += _tok_width(t)
        else:
            break
    return ind


def _break_midline_by_do(raw_lines: list[list[tuple[str, str]]]) -> list[list[tuple[str, str]]]:
    """Before renaming/tightening, split multiline mid-line `by <tac1>` / `do <item1>`
    onto a new line at `<tac1>`'s original column so column-aligned following tactics/items
    share the exact same line-leading indent and survive prefix tightening/renaming/rank-indent."""
    non_empty = [
        ln for ln in raw_lines
        if any(k not in ('ws', 'comment') for k, _ in ln)
    ]
    out: list[list[tuple[str, str]]] = []
    n = len(non_empty)
    for idx, ln in enumerate(non_empty):
        next_ind = _line_indent(non_empty[idx + 1]) if idx + 1 < n else 0
        cur_ind = _line_indent(ln)
        if next_ind > cur_ind:
            col = 0
            cands: list[tuple[int, int]] = []  # (split_idx, tac_col)
            m = len(ln)
            for j, (k, t) in enumerate(ln):
                if k == 'ident' and t in ('by', 'do'):
                    # Find first non-ws/non-comment token after `by`/`do`
                    c2 = col + _tok_width(t)
                    j2 = j + 1
                    while j2 < m and ln[j2][0] in ('ws', 'comment'):
                        c2 += _tok_width(ln[j2][1])
                        j2 += 1
                    if j2 < m and c2 <= next_ind:
                        cands.append((j2, c2))
                col += _tok_width(t)
            if cands:
                # Prefer exact column match `tac_col == next_ind`, else deepest `tac_col <= next_ind`
                exact = [c for c in cands if c[1] == next_ind]
                split_idx, tac_col = exact[0] if exact else cands[-1]
                out.append(ln[:split_idx])
                out.append([('ws', ' ' * tac_col)] + ln[split_idx:])
                continue
        out.append(ln)
    return out


def minify_source(
    src: str,
    rename_map: dict[str, str],
    *,
    tighten_delims: bool = True,
    compress_indent: bool = True,
) -> str:
    """Strip comments/blanks, tighten non-layout delimiters, compress safe indents, and apply rename_map."""
    toks = tokenize_lean(src)
    # Split into raw lines BEFORE renaming/tightening so original columns are exact
    raw_lines: list[list[tuple[str, str]]] = []
    cur: list[tuple[str, str]] = []
    for k, t in toks:
        if k == 'nl':
            raw_lines.append(cur)
            cur = []
        elif k == 'comment' and '\n' in t:
            parts = t.split('\n')
            cur.append(('ws', ' ' * _tok_width(parts[0])))
            for p in parts[1:]:
                raw_lines.append(cur)
                cur = [('ws', ' ' * _tok_width(p))] if p else []
        else:
            cur.append((k, t))
    if cur:
        raw_lines.append(cur)

    norm_lines = _break_midline_by_do(raw_lines)

    lines = []
    for ln in norm_lines:
        cleaned_ln = []
        for k, t in ln:
            if k == 'comment':
                cleaned_ln.append(('ws', ' '))
            elif k == 'ident' and t in rename_map:
                cleaned_ln.append(('ident', rename_map[t]))
            else:
                cleaned_ln.append((k, t))
        lines.append(cleaned_ln)

    parsed_lines: list[tuple[int, str]] = []
    for line in lines:
        indent = 0
        start = 0
        while start < len(line) and line[start][0] == 'ws':
            for ch in line[start][1]:
                indent += 2 if ch == '\t' else 1
            start += 1
        end = len(line)
        while end > start and line[end - 1][0] == 'ws':
            end -= 1
        body = line[start:end]
        if not body:
            continue

        collapsed = []
        for k, t in body:
            if k == 'ws':
                if collapsed and collapsed[-1][0] != 'ws':
                    collapsed.append(('ws', ' '))
            else:
                collapsed.append((k, t))

        if tighten_delims:
            tight = []
            for idx, (k, t) in enumerate(collapsed):
                if k == 'ws':
                    prev_k, prev_t = tight[-1] if tight else (None, '')
                    next_k, next_t = collapsed[idx + 1] if idx + 1 < len(collapsed) else (None, '')
                    following = collapsed[idx + 2][1] if idx + 2 < len(collapsed) else ''
                    if would_join_token(prev_t, next_t, following):
                        tight.append((k, t))
                        continue
                    if prev_k in ('ident', 'num') and next_k in ('ident', 'num'):
                        tight.append((k, t))
                        continue
                    if prev_k == 'op' and prev_t in NO_SPACE_AFTER:
                        continue
                    if prev_k == 'op' and prev_t == ';' and (next_k in ('ident', 'num', 'qident') or next_t in SAFE_OPEN):
                        continue
                    if next_k == 'op' and next_t in NO_SPACE_BEFORE:
                        continue
                    if next_k == 'op' and next_t == ':=' and (prev_k in SAFE_BEFORE_ASSIGN or prev_t in SAFE_CLOSE or prev_t in UNICODE_ATOM):
                        continue
                    if prev_k == 'op' and prev_t == ':=' and (next_k in SAFE_BEFORE_ASSIGN or next_t in SAFE_OPEN or next_t in UNICODE_ATOM):
                        continue
                    # R1+: drop spaces around unambiguous binary operators when adjacent to atom/bracket
                    if next_k == 'op' and next_t in SAFE_BINOP and (prev_k in SAFE_BEFORE_ASSIGN or prev_t in SAFE_CLOSE or prev_t in UNICODE_ATOM):
                        continue
                    if prev_k == 'op' and prev_t in SAFE_BINOP and (next_k in SAFE_BEFORE_ASSIGN or next_t in SAFE_OPEN or next_t in UNICODE_ATOM):
                        # Guard `/` before `-` (`/-` starts a block comment)
                        if not (prev_t == '/' and next_t.startswith('-')):
                            continue
                    # R1 v15/v16: drop space after `∀`, `∃`, single `|`, between `}` and `{`/`(`/etc., and `]` before `at`/`using`/`with`
                    if prev_k == 'op' and prev_t in ('∀', '∃') and (next_k in ('ident', 'qident') or next_t in ('(', '{', '[')):
                        continue
                    if prev_k == 'op' and prev_t == '|' and (next_k in ('ident', 'num', 'qident', 'str', 'char') or next_t in SAFE_OPEN or next_t in UNICODE_ATOM):
                        continue
                    if prev_k == 'op' and prev_t == '}' and next_k == 'op' and next_t in ('{', '(', '[', '⟨'):
                        continue
                    if prev_k == 'op' and prev_t == ']' and next_k == 'ident' and next_t in ('at', 'using', 'with'):
                        continue
                    # R1 v7/v9: drop spaces around single `:` (never adjacent to string literals or other ops)
                    if next_k == 'op' and next_t == ':' and (prev_k in ('ident', 'num', 'qident', 'char') or prev_t in SAFE_CLOSE or prev_t in UNICODE_ATOM):
                        continue
                    if prev_k == 'op' and prev_t == ':' and (next_k in ('ident', 'num', 'qident', 'char') or next_t in SAFE_OPEN or next_t in UNICODE_ATOM or next_t == '∀'):
                        continue
                    tight.append((k, t))
                else:
                    tight.append((k, t))
            collapsed = tight

        parsed_lines.append((indent, ''.join(t for _, t in collapsed)))

    if not compress_indent:
        return '\n'.join(' ' * ind + txt for ind, txt in parsed_lines) + '\n'

    out_lines = []
    i = 0
    n = len(parsed_lines)
    while i < n:
        j = i + 1
        while j < n and parsed_lines[j][0] > 0:
            j += 1
        block = parsed_lines[i:j]
        has_bullet = any('·' in txt for _, txt in block)
        if len(block) <= 1:
            for ind, txt in block:
                out_lines.append(' ' * ind + txt)
        elif has_bullet or any(
            '{' in txt and txt.count('{') > txt.count('}') and ':=' in txt
            for _, txt in block
        ):
            # In tactic bullets or multiline records, preserve relative columns.
            min_nz = min((ind for ind, _ in block if ind > 0), default=0)
            shift = max(0, min_nz - 1)
            for ind, txt in block:
                out_lines.append(' ' * (ind - shift if ind > 0 else 0) + txt)
        else:
            levels = sorted({ind for ind, _ in block})
            imap = {lv: idx for idx, lv in enumerate(levels)}
            for ind, txt in block:
                out_lines.append(' ' * imap[ind] + txt)
        i = j

    return '\n'.join(out_lines) + '\n'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input_dir', type=Path)
    ap.add_argument('output_dir', type=Path)
    ap.add_argument('--modules', nargs='*', help='optional list of module names to process')
    ap.add_argument('--keep-file', action='append', default=[], help='module name whose declarations are frozen')
    ap.add_argument('--keep-symbol', action='append', default=[], help='symbol name to freeze')
    ap.add_argument('--no-rename', action='store_true', help='skip identifier alpha-renaming')
    ap.add_argument('--no-delims', action='store_true', help='skip delimiter tightening')
    args = ap.parse_args()

    _mod_name_re = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
    if args.modules:
        for m in args.modules:
            if not _mod_name_re.fullmatch(m):
                ap.error(f'Invalid module name (must be a plain identifier): {m!r}')
        paths = {m: args.input_dir / f'{m}.lean' for m in args.modules}
    else:
        paths = {p.stem: p for p in sorted(args.input_dir.glob('*.lean'))}
    files = {m: p.read_text(encoding='utf-8') for m, p in paths.items()}
    raw_total = sum(len(s.encode('utf-8')) for s in files.values())

    rename_map = {} if args.no_rename else collect_rename_map(
        files, set(args.keep_symbol), set(args.keep_file)
    )
    args.output_dir.mkdir(parents=True, exist_ok=True)
    out_root = args.output_dir.resolve()
    out_total = 0
    for m, src in files.items():
        out_src = minify_source(src, rename_map, tighten_delims=not args.no_delims)
        data = out_src.encode('utf-8')
        out_path = (args.output_dir / f'{m}.lean').resolve()
        if not out_path.is_relative_to(out_root):
            ap.error(f'Output path escapes --output-dir: {out_path}')
        out_path.write_bytes(data)
        out_total += len(data)

    print(f'R1: {len(files)} files, {raw_total:,} B -> {out_total:,} B '
          f'({out_total - raw_total:+,} B, {(out_total - raw_total) / raw_total * 100:+.2f}%), '
          f'renamed {len(rename_map)} symbols')


if __name__ == '__main__':
    main()
