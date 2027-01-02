#!/usr/bin/env python3
"""R4 declaration-tree shaker for Lean 4 packaging copies (never modifies src/).

Computes every declaration reachable from specified root modules/declarations
through both source-level dependencies (including decide +kernel unfolding
targets) and elaboration-required effects (instances, @[simp]/@[ext]/etc.
attributes, notation/syntax/macro/elab, open/export/attribute).

Runs cleanly under `python3 -I -B` with a 4 GiB memory cap.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import resource
import subprocess
import sys


RLIMIT_BYTES = 4 * 1024 * 1024 * 1024  # 4 GiB

EXTERNAL_ROOTS = frozenset({
    "Init", "Std", "Lean", "Mathlib", "Batteries", "Qq", "Aesop",
    "ProofWidgets", "ImportGraph", "Plausible", "ShrincsGolf",
})

# Attributes that Lean's elaborator / tactics consult without explicit kernel references.
ELAB_ATTRS = frozenset({
    "simp", "ext", "norm_cast", "coe", "instance", "reducible", "semireducible",
    "irreducible", "inline", "always_inline", "specialize", "match_pattern",
    "aesop", "grind", "gcongr", "positivity", "measurability", "fun_prop",
    "continuity", "to_additive", "csimp", "macro_inline", "elab_as_elim",
    "default_instance", "app_unexpander", "delab", "pp_nodot",
})

KEYWORDS = frozenset({
    "theorem", "lemma", "def", "abbrev", "opaque", "axiom", "structure",
    "class", "inductive", "instance", "example", "mutual", "where", "with",
    "by", "fun", "match", "if", "then", "else", "let", "have", "show",
    "from", "in", "do", "for", "return", "try", "catch", "finally",
    "open", "namespace", "section", "end", "variable", "universe", "import",
    "set_option", "attribute", "export", "private", "protected", "noncomputable",
    "partial", "unsafe", "local", "scoped", "deriving", "extends", "Type",
    "Prop", "Sort", "true", "false", "calc",
})

DECL_KEYWORDS = frozenset({
    "theorem", "lemma", "def", "abbrev", "opaque", "axiom",
    "structure", "class", "inductive", "instance", "example", "mutual",
})

EFFECT_CMD_KEYWORDS = frozenset({
    "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "syntax", "macro", "macro_rules", "elab", "elab_rules",
    "declare_syntax_cat", "initialize", "builtin_initialize",
    "register_simp_attr", "attribute", "export",
})

CONTEXT_CMD_KEYWORDS = frozenset({
    "namespace", "section", "end", "open", "variable", "universe",
    "set_option", "noncomputable",
})

DIAG_CMD_PREFIXES = ("#print", "#check", "#eval", "#reduce", "#lint", "#guard_msgs")

MODIFIER_WORDS = frozenset({
    "private", "protected", "noncomputable", "partial", "unsafe", "local", "scoped",
})

IDENT_RE = re.compile(r"(?<![0-9A-Za-z_'])[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
DOT_FIELD_RE = re.compile(r"\.([A-Za-z_][A-Za-z0-9_']*)")
ATTR_RE = re.compile(r"@\[([^\]]+)\]")
HEADER_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_'.]+)", re.M)


def set_memory_limit() -> None:
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        if hard == resource.RLIM_INFINITY or hard >= RLIMIT_BYTES:
            resource.setrlimit(resource.RLIMIT_AS, (RLIMIT_BYTES, hard))
    except (ValueError, OSError):
        pass  # macOS RLIMIT_AS can be unsupported; stay lightweight regardless


COMMENT_STR_RE = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"')


def strip_comments_and_strings(text: str) -> str:
    """Fast regex-accelerated comment & string stripper preserving line breaks."""
    out: list[str] = []
    pos = 0
    n = len(text)
    while pos < n:
        m = COMMENT_STR_RE.search(text, pos)
        if m is None:
            out.append(text[pos:])
            break
        start, end = m.span()
        if start > pos:
            out.append(text[pos:start])
        tok = m.group(0)
        if tok == "/-":
            depth = 1
            i = end
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
            pos = i
        elif tok.startswith("--"):
            pos = end
        else:
            # String literal: preserve newlines so line counts match
            nl = tok.count("\n")
            if nl:
                out.append("\n" * nl)
            out.append(" ")
            pos = end
    return "".join(out)


def extract_imports(stripped: str) -> list[str]:
    imps = []
    for line in stripped.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("import "):
            parts = s.split()
            if len(parts) >= 2:
                imps.append(parts[1])
        else:
            break
    return imps


@dataclass
class Block:
    kind: str  # "import", "context", "decl", "effect", "diag", "scope_open", "scope_close"
    keyword: str
    text: str
    stripped: str
    ns_prefix: str = ""
    names: list[str] = field(default_factory=list)  # short + field/ctor names
    full_names: list[str] = field(default_factory=list)
    is_effect: bool = False
    effect_reason: str = ""
    uses_decide: bool = False
    scope_name: str = ""  # for namespace/section/end
    tokens: set[str] = field(default_factory=set)


@dataclass
class ParsedModule:
    name: str
    raw_bytes: int
    imports: list[str]
    blocks: list[Block]
    has_effects: bool = False


def first_code_word(line: str) -> tuple[str, str]:
    """Return (first_word, rest) after skipping leading whitespace, modifiers, @[...], set_option ... in."""
    s = line.strip()
    if not s:
        return "", ""
    if s.startswith("#"):
        tok = s.split()[0]
        return tok, s[len(tok):].strip()
    # Skip @[...] attributes on the same line
    while s.startswith("@["):
        end = s.find("]")
        if end < 0:
            return "@[", s
        s = s[end + 1:].strip()
    # Skip set_option ... in
    if s.startswith("set_option ") and " in" in s:
        m = re.match(r"set_option\s+\S+\s+\S+\s+in\s+(.*)", s)
        if m:
            s = m.group(1).strip()
    # Skip modifiers
    parts = s.split()
    i = 0
    while i < len(parts) and parts[i] in MODIFIER_WORDS:
        i += 1
    if i >= len(parts):
        # e.g. bare `noncomputable section` handled below
        return parts[0] if parts else "", " ".join(parts[1:]) if len(parts) > 1 else ""
    kw = parts[i]
    # Special case: `noncomputable section`
    if kw == "section" and i > 0 and "noncomputable" in parts[:i]:
        return "section", " ".join(parts[i + 1:])
    return kw, " ".join(parts[i + 1:])


def is_top_level_start(raw_line: str, stripped_line: str) -> bool:
    """Detect whether a column-0 line starts a new Lean top-level command."""
    if not raw_line or raw_line[0].isspace():
        return False
    s = stripped_line.strip()
    if not s:
        return False
    if s.startswith("@[") or s.startswith("#"):
        return True
    kw, _ = first_code_word(s)
    return (
        kw in DECL_KEYWORDS
        or kw in EFFECT_CMD_KEYWORDS
        or kw in CONTEXT_CMD_KEYWORDS
        or kw == "import"
        or kw == "deriving"
    )


def extract_decl_names(kw: str, stripped_block: str, ns_prefix: str) -> tuple[list[str], list[str]]:
    """Extract defined short names (and structure fields / inductive ctors) + full names."""
    short_names: list[str] = []
    full_names: list[str] = []

    def add_name(raw_name: str) -> None:
        raw_name = raw_name.strip("«»")
        if not raw_name or raw_name in KEYWORDS:
            return
        if raw_name.startswith("_root_."):
            fq = raw_name[len("_root_."):]
            sn = fq.rsplit(".", 1)[-1]
        else:
            sn = raw_name.rsplit(".", 1)[-1]
            fq = f"{ns_prefix}.{raw_name}" if ns_prefix else raw_name
        if sn not in short_names:
            short_names.append(sn)
        if fq not in full_names:
            full_names.append(fq)

    if kw == "mutual":
        for m in re.finditer(
            r"(?m)^\s*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
            r"(?:def|theorem|lemma|abbrev|inductive|structure)\s+([A-Za-z_«][A-Za-z0-9_'.»]*)",
            stripped_block,
        ):
            add_name(m.group(1))
        return short_names, full_names

    if kw in ("theorem", "lemma", "def", "abbrev", "opaque", "axiom", "structure", "class", "inductive", "instance"):
        m = re.search(
            rf"\b{kw}\s+([A-Za-z_«][A-Za-z0-9_'.»]*)",
            stripped_block,
        )
        if m:
            cand = m.group(1)
            # Anonymous instance: `instance : Foo` or `instance [Bar] : Foo`
            if kw == "instance" and cand in ("where", "by", "of"):
                pass
            else:
                add_name(cand)
                parent_fq = full_names[0] if full_names else ""
                if kw in ("structure", "class"):
                    # Extract field names after `where`
                    wm = re.search(r"\bwhere\b(.*)", stripped_block, re.S)
                    if wm:
                        for fline in wm.group(1).splitlines():
                            fm = re.match(r"^\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::|:=|\(|\{|\[)", fline)
                            if fm and fm.group(1) not in KEYWORDS:
                                fn = fm.group(1)
                                short_names.append(fn)
                                if parent_fq:
                                    full_names.append(f"{parent_fq}.{fn}")
                elif kw == "inductive":
                    for cline in stripped_block.splitlines()[1:]:
                        cm = re.match(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_']*)", cline)
                        if cm and cm.group(1) not in KEYWORDS:
                            cn = cm.group(1)
                            short_names.append(cn)
                            if parent_fq:
                                full_names.append(f"{parent_fq}.{cn}")
    return short_names, full_names


def check_elab_effect(kw: str, stripped_block: str) -> tuple[bool, str]:
    if kw == "instance":
        return True, "instance"
    if kw in EFFECT_CMD_KEYWORDS:
        return True, kw
    for m in ATTR_RE.finditer(stripped_block):
        attrs = [a.strip().split()[0].lstrip("+-") for a in m.group(1).split(",") if a.strip()]
        for a in attrs:
            if a in ELAB_ATTRS:
                return True, f"@[{a}]"
    if kw in ("structure", "class", "inductive") and re.search(r"\bderiving\b", stripped_block):
        return True, "deriving"
    return False, ""


def extract_ident_tokens(stripped_block: str) -> set[str]:
    toks: set[str] = set()
    for m in IDENT_RE.finditer(stripped_block):
        tok = m.group(0)
        if tok in KEYWORDS:
            continue
        toks.add(tok)
        if "." in tok:
            parts = tok.split(".")
            for k in range(1, len(parts)):
                sub = ".".join(parts[k:])
                if sub not in KEYWORDS:
                    toks.add(sub)
                pre = ".".join(parts[:k])
                if pre not in KEYWORDS:
                    toks.add(pre)
    for m in DOT_FIELD_RE.finditer(stripped_block):
        f = m.group(1)
        if f not in KEYWORDS:
            toks.add(f)
    return toks


def parse_module(name: str, text: str) -> ParsedModule:
    stripped = strip_comments_and_strings(text)
    raw_lines = text.splitlines(keepends=True)
    str_lines = stripped.splitlines(keepends=True)
    # Pad str_lines if trailing newline differs
    while len(str_lines) < len(raw_lines):
        str_lines.append("")

    imports = extract_imports(stripped)
    blocks: list[Block] = []
    ns_stack: list[tuple[str, str]] = []  # (kind: "namespace"|"section", name)

    # Group lines into top-level blocks; attach leading doc comments / @[...] / `set_option ... in`
    n = len(raw_lines)
    i = 0
    in_mutual = False
    pending_raw: list[str] = []
    pending_str: list[str] = []

    def cur_ns() -> str:
        return ".".join(nm for k, nm in ns_stack if k == "namespace" and nm)

    def flush_block(b_raw: list[str], b_str: list[str]) -> None:
        raw_txt = "".join(b_raw)
        str_txt = "".join(b_str)
        # Find first non-empty code line in str_txt
        first_line = ""
        for sl in str_txt.splitlines():
            if sl.strip():
                first_line = sl
                break
        if not first_line:
            if raw_txt.strip():
                blocks.append(Block(kind="context", keyword="comment", text=raw_txt, stripped=str_txt))
            return
        kw, rest = first_code_word(first_line)
        # Skip modifier/attr-only header lines to find actual decl keyword
        if kw == "@[" or kw == "set_option":
            for sl in str_txt.splitlines():
                s = sl.strip()
                if not s or s.startswith("@["):
                    continue
                if s.startswith("set_option ") and s.endswith(" in"):
                    continue
                kw2, rest2 = first_code_word(s)
                if kw2 in DECL_KEYWORDS or kw2 in EFFECT_CMD_KEYWORDS:
                    kw, rest = kw2, rest2
                    break

        if kw == "import":
            blocks.append(Block(kind="import", keyword="import", text=raw_txt, stripped=str_txt))
            return
        if kw in ("namespace", "section"):
            sname = rest.split()[0] if rest.split() else ""
            ns_stack.append((kw, sname))
            blocks.append(Block(kind="scope_open", keyword=kw, text=raw_txt, stripped=str_txt, scope_name=sname))
            return
        if kw == "end":
            sname = rest.split()[0] if rest.split() else ""
            if ns_stack:
                ns_stack.pop()
            blocks.append(Block(kind="scope_close", keyword="end", text=raw_txt, stripped=str_txt, scope_name=sname))
            return
        if kw in CONTEXT_CMD_KEYWORDS:
            blocks.append(Block(kind="context", keyword=kw, text=raw_txt, stripped=str_txt))
            return
        if any(kw.startswith(p) for p in DIAG_CMD_PREFIXES) or kw == "example":
            blocks.append(Block(kind="diag", keyword=kw, text=raw_txt, stripped=str_txt))
            return

        is_eff, eff_reason = check_elab_effect(kw, str_txt)
        ns = cur_ns()
        snames, fnames = extract_decl_names(kw, str_txt, ns)
        toks = extract_ident_tokens(str_txt)
        # Remove own short names from tokens to avoid self-loops (harmless either way)
        uses_dec = bool(re.search(r"\bdecide\b", str_txt))
        kind = "effect" if (kw in EFFECT_CMD_KEYWORDS) else "decl"
        blocks.append(Block(
            kind=kind,
            keyword=kw,
            text=raw_txt,
            stripped=str_txt,
            ns_prefix=ns,
            names=snames,
            full_names=fnames,
            is_effect=is_eff,
            effect_reason=eff_reason,
            uses_decide=uses_dec,
            tokens=toks,
        ))

    cur_raw: list[str] = []
    cur_str: list[str] = []
    while i < n:
        rl = raw_lines[i]
        sl = str_lines[i]
        s = sl.strip()

        # Inside a mutual block: accumulate until column-0 `end`
        if in_mutual:
            cur_raw.append(rl)
            cur_str.append(sl)
            if not rl[0].isspace() and s == "end":
                flush_block(cur_raw, cur_str)
                cur_raw, cur_str = [], []
                in_mutual = False
            i += 1
            continue

        # Leading doc-comment / attribute / `set_option ... in` attaches to next command
        if not cur_raw and (
            rl.startswith("/--")
            or s.startswith("@[")
            or (s.startswith("set_option ") and s.endswith(" in"))
        ):
            pending_raw.append(rl)
            pending_str.append(sl)
            i += 1
            continue

        if is_top_level_start(rl, sl):
            # Check if this is an attribute or `set_option ... in` prefixing a new decl
            if s.startswith("@[") or (s.startswith("set_option ") and s.endswith(" in")):
                if cur_raw:
                    flush_block(cur_raw, cur_str)
                    cur_raw, cur_str = [], []
                pending_raw.append(rl)
                pending_str.append(sl)
                i += 1
                continue
            if cur_raw:
                flush_block(cur_raw, cur_str)
                cur_raw, cur_str = [], []
            cur_raw = pending_raw + [rl]
            cur_str = pending_str + [sl]
            pending_raw, pending_str = [], []
            kw, _ = first_code_word(s)
            if kw == "mutual":
                in_mutual = True
            elif kw in ("import", "namespace", "section", "end", "open", "variable", "universe", "set_option") and not s.endswith(" in"):
                # Single-line context/import commands flush immediately unless next line is indented
                while i + 1 < n and raw_lines[i + 1] and raw_lines[i + 1][0].isspace() and str_lines[i + 1].strip():
                    i += 1
                    cur_raw.append(raw_lines[i])
                    cur_str.append(str_lines[i])
                flush_block(cur_raw, cur_str)
                cur_raw, cur_str = [], []
            i += 1
            continue

        if cur_raw:
            cur_raw.append(rl)
            cur_str.append(sl)
        else:
            pending_raw.append(rl)
            pending_str.append(sl)
        i += 1

    if cur_raw or pending_raw:
        flush_block(cur_raw + pending_raw, cur_str + pending_str)

    has_eff = any(b.is_effect for b in blocks)
    return ParsedModule(name=name, raw_bytes=len(text.encode("utf-8")), imports=imports, blocks=blocks, has_effects=has_eff)


class SourceLoader:
    """Read Lean source files either from a git commit/ref or from a local src/ directory."""
    def __init__(self, git_ref: str | None, src_dir: Path | None):
        self.git_ref = git_ref
        self.src_dir = src_dir
        self._available: set[str] | None = None
        self._git_batch: subprocess.Popen | None = None

    def available_modules(self) -> set[str]:
        if self._available is None:
            if self.git_ref:
                out = subprocess.check_output(
                    ["git", "ls-tree", "-r", "--name-only", self.git_ref, "src"],
                    text=True,
                )
                self._available = {
                    line[4:-5].replace("/", ".")
                    for line in out.splitlines()
                    if line.startswith("src/") and line.endswith(".lean")
                }
            else:
                assert self.src_dir is not None
                self._available = {
                    p.relative_to(self.src_dir).with_suffix("").as_posix().replace("/", ".")
                    for p in self.src_dir.rglob("*.lean")
                }
        return self._available

    def read(self, mod: str) -> str:
        rel = mod.replace(".", "/") + ".lean"
        if self.git_ref:
            if self._git_batch is None:
                self._git_batch = subprocess.Popen(
                    ["git", "cat-file", "--batch"],
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                )
            assert self._git_batch.stdin and self._git_batch.stdout
            self._git_batch.stdin.write(f"{self.git_ref}:src/{rel}\n".encode("utf-8"))
            self._git_batch.stdin.flush()
            header = self._git_batch.stdout.readline().decode("utf-8").strip()
            parts = header.split()
            if len(parts) < 3 or parts[1] == "missing":
                raise FileNotFoundError(f"{self.git_ref}:src/{rel}")
            size = int(parts[2])
            data = self._git_batch.stdout.read(size)
            self._git_batch.stdout.read(1)  # trailing newline
            return data.decode("utf-8", errors="replace")
        assert self.src_dir is not None
        return (self.src_dir / rel).read_text(encoding="utf-8")

    def close(self) -> None:
        if self._git_batch is not None:
            if self._git_batch.stdin:
                self._git_batch.stdin.close()
            self._git_batch.wait()
            self._git_batch = None


def build_closure(loader: SourceLoader, root_mods: list[str]) -> dict[str, ParsedModule]:
    avail = loader.available_modules()
    parsed: dict[str, ParsedModule] = {}
    q = deque(root_mods)
    while q:
        m = q.popleft()
        if m in parsed or m not in avail:
            continue
        pm = parse_module(m, loader.read(m))
        parsed[m] = pm
        for imp in pm.imports:
            if imp not in parsed and imp in avail and imp.split(".")[0] not in EXTERNAL_ROOTS:
                q.append(imp)
    return parsed


def compute_trans_imports(parsed: dict[str, ParsedModule]) -> tuple[dict[str, int], dict[str, int]]:
    """Return (mod_id, trans_bitmask) where bit `mod_id[d]` is set in `trans_bitmask[m]` iff m reaches d."""
    mod_id = {m: i for i, m in enumerate(parsed)}
    memo: dict[str, int] = {}
    for m in parsed:
        if m in memo:
            continue
        stack = [(m, False)]
        vis: set[str] = set()
        while stack:
            cur, done = stack.pop()
            if cur in memo:
                continue
            if done:
                mask = 1 << mod_id[cur]
                for imp in parsed[cur].imports:
                    if imp in memo:
                        mask |= memo[imp]
                memo[cur] = mask
            else:
                if cur in vis:
                    continue
                vis.add(cur)
                stack.append((cur, True))
                for imp in parsed[cur].imports:
                    if imp in parsed and imp not in memo:
                        stack.append((imp, False))
    return mod_id, memo


def shake(
    parsed: dict[str, ParsedModule],
    root_mods: list[str],
    root_decls: list[str] | None = None,
    family_prefix: str | None = None,
) -> dict:
    mod_id, trans_mask = compute_trans_imports(parsed)
    id_to_mod = [None] * len(mod_id)
    for m, idx in mod_id.items():
        id_to_mod[idx] = m
    _local_eff_re = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:local|private)\b")
    effect_mods_mask = 0
    for m, pm in parsed.items():
        if any(b.is_effect and not _local_eff_re.match(b.stripped.lstrip()) for b in pm.blocks):
            effect_mods_mask |= 1 << mod_id[m]

    # Index declarations by token -> (mod_mask, {mod_idx: [decl_idx, ...]}).
    # R4+: `private` non-effect declarations are only visible within their defining module.
    tok_mod_mask: dict[str, int] = defaultdict(int)
    tok_mod_decls: dict[str, dict[int, list[int]]] = defaultdict(lambda: defaultdict(list))
    priv_mod_decls: dict[int, dict[str, list[int]]] = defaultdict(lambda: defaultdict(list))
    _priv_re = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|unsafe|partial)\s+)*private\b")
    for m, pm in parsed.items():
        mid = mod_id[m]
        mbit = 1 << mid
        for idx, b in enumerate(pm.blocks):
            if b.kind not in ("decl", "effect"):
                continue
            keys = set(b.names)
            for fq in b.full_names:
                keys.add(fq)
                parts = fq.split(".")
                for k in range(1, len(parts)):
                    keys.add(".".join(parts[k:]))
            is_priv = bool(_priv_re.match(b.stripped.lstrip())) and not b.is_effect
            if is_priv:
                for key in keys:
                    priv_mod_decls[mid][key].append(idx)
            else:
                for key in keys:
                    tok_mod_mask[key] |= mbit
                    tok_mod_decls[key][mid].append(idx)

    live_decls: set[tuple[str, int]] = set()
    live_mods: set[str] = set()
    kept_by_effect: set[tuple[str, int]] = set()
    kept_by_decide: set[tuple[str, int]] = set()
    q: deque[tuple[str, int]] = deque()

    def mark_decl(m: str, idx: int, via_effect: bool = False) -> None:
        key = (m, idx)
        if key in live_decls:
            return
        live_decls.add(key)
        if via_effect:
            kept_by_effect.add(key)
        if parsed[m].blocks[idx].uses_decide:
            kept_by_decide.add(key)
        q.append(key)
        mark_mod_live(m)

    def mark_mod_live(m: str) -> None:
        if m in live_mods:
            return
        live_mods.add(m)
        pm = parsed[m]
        # Keep all elaboration effects in live module
        for idx, b in enumerate(pm.blocks):
            if b.is_effect:
                mark_decl(m, idx, via_effect=True)
        # Keep all elaboration-effect providers transitively imported by live module
        eff_deps = trans_mask[m] & effect_mods_mask
        while eff_deps:
            lsb = eff_deps & -eff_deps
            dep = id_to_mod[lsb.bit_length() - 1]
            eff_deps ^= lsb
            if dep != m:
                for idx, b in enumerate(parsed[dep].blocks):
                    if b.is_effect and not _local_eff_re.match(b.stripped.lstrip()):
                        mark_decl(dep, idx, via_effect=True)

    # Seed BFS from roots
    root_decl_set = set(root_decls) if root_decls else None
    for rm in root_mods:
        if rm not in parsed:
            continue
        for idx, b in enumerate(parsed[rm].blocks):
            if b.kind not in ("decl", "effect"):
                continue
            if root_decl_set is None:
                mark_decl(rm, idx)
            else:
                if any(n in root_decl_set for n in b.names + b.full_names):
                    mark_decl(rm, idx)

    done_mod_tok: set[tuple[str, str]] = set()
    while q:
        m, idx = q.popleft()
        b = parsed[m].blocks[idx]
        mid_m = mod_id[m]
        allowed_mask = trans_mask[m]
        local_priv = priv_mod_decls.get(mid_m)
        for tok in b.tokens:
            if local_priv and tok in local_priv:
                for cidx in local_priv[tok]:
                    if (m, cidx) not in live_decls:
                        mark_decl(m, cidx)
            if tok not in tok_mod_mask:
                continue
            mt = (m, tok)
            if mt in done_mod_tok:
                continue
            done_mod_tok.add(mt)
            hits = allowed_mask & tok_mod_mask[tok]
            if not hits:
                continue
            by_mod = tok_mod_decls[tok]
            while hits:
                lsb = hits & -hits
                cmid = lsb.bit_length() - 1
                hits ^= lsb
                cm = id_to_mod[cmid]
                for cidx in by_mod[cmid]:
                    if (cm, cidx) not in live_decls:
                        mark_decl(cm, cidx)

    # Compute byte & module statistics (optionally scoped to family_prefix)
    stats = {
        "total_modules": 0,
        "live_modules": 0,
        "dropped_modules": 0,
        "total_bytes": 0,
        "shaken_bytes": 0,
        "saved_bytes": 0,
        "total_decls": 0,
        "live_decls": 0,
        "dropped_decls": 0,
        "effect_kept_decls": 0,
        "decide_kept_decls": 0,
        "by_family": {},
    }
    fam_stats: dict[str, dict[str, int]] = defaultdict(lambda: {
        "total_mods": 0, "live_mods": 0, "total_bytes": 0, "shaken_bytes": 0,
        "total_decls": 0, "live_decls": 0,
    })

    def family_of(mod: str) -> str:
        for p in (
            "SignLog", "Sign", "HT3", "Verifier", "Keygen",
            "Uniform2752", "Uniform2754Paired", "Uniform2754Rim", "Uniform2754Chain",
            "Uniform2754High", "Uniform2754Outside", "Uniform2754Small", "Uniform2754Late",
            "Uniform2754Incomplete", "Uniform2754", "Alias29", "Reader", "ShrincsGolf",
        ):
            if mod.startswith(p):
                return p
        return "Other"

    emitted_texts: dict[str, str] = {}

    # Identify modules that actually have live declarations vs dropped/barrel modules
    emitted_mods = set()
    for m, pm in parsed.items():
        if family_prefix and not m.startswith(family_prefix):
            continue
        mod_live_decls = [idx for idx, b in enumerate(pm.blocks) if b.kind in ("decl", "effect") and (m, idx) in live_decls]
        if m in live_mods and mod_live_decls:
            emitted_mods.add(m)

    # Transitive import forwarding for dropped / barrel modules (0 live decls)
    fwd_cache: dict[str, list[str]] = {}
    def forward_imports(mod: str, seen: set[str] | None = None) -> list[str]:
        if mod in fwd_cache:
            return fwd_cache[mod]
        if mod.split(".")[0] in EXTERNAL_ROOTS or mod in emitted_mods:
            return [mod]
        if mod not in parsed:
            return []
        if seen is None:
            seen = set()
        if mod in seen:
            return []
        seen.add(mod)
        out: list[str] = []
        for imp in parsed[mod].imports:
            for r in forward_imports(imp, seen):
                if r not in out:
                    out.append(r)
        fwd_cache[mod] = out
        return out

    # Track defined vs live namespaces and per-namespace declared names so we can
    # prune `open DeadNs` and `open Ns (deadDecl ...)` directives safely.
    defined_ns: set[str] = set()
    live_ns: set[str] = set()
    defined_ns_names: dict[str, set[str]] = defaultdict(set)
    live_ns_names: dict[str, set[str]] = defaultdict(set)

    def _add_ns_prefixes(target: set[str], ns: str) -> None:
        if not ns:
            return
        parts = ns.split(".")
        for k in range(1, len(parts) + 1):
            target.add(".".join(parts[:k]))

    for m, pm in parsed.items():
        for idx, b in enumerate(pm.blocks):
            if b.kind == "scope_open" and b.keyword == "namespace" and b.scope_name:
                _add_ns_prefixes(defined_ns, b.ns_prefix)
                _add_ns_prefixes(defined_ns, b.scope_name)
            if b.kind in ("decl", "effect"):
                _add_ns_prefixes(defined_ns, b.ns_prefix)
                is_live = (m, idx) in live_decls
                if is_live:
                    _add_ns_prefixes(live_ns, b.ns_prefix)
                for fn in b.full_names:
                    if "." in fn:
                        ns_part, leaf = fn.rsplit(".", 1)
                        _add_ns_prefixes(defined_ns, ns_part)
                        defined_ns_names[ns_part].add(leaf)
                        if is_live:
                            _add_ns_prefixes(live_ns, ns_part)
                            live_ns_names[ns_part].add(leaf)
                if b.ns_prefix:
                    for nm in b.names:
                        defined_ns_names[b.ns_prefix].add(nm)
                        if is_live:
                            live_ns_names[b.ns_prefix].add(nm)

    dead_ns = defined_ns - live_ns
    _open_paren_re = re.compile(r'^(\s*open\s+)([A-Za-z0-9_.\']+)\s*\(([^)]*)\)(\s*)$')

    def _is_dead_ns(ns: str, cur_ns: str) -> bool:
        if ns in dead_ns:
            return True
        if cur_ns:
            parts = cur_ns.split(".")
            for k in range(len(parts), 0, -1):
                cand = ".".join(parts[:k]) + "." + ns
                if cand in live_ns:
                    return False
                if cand in dead_ns:
                    return True
        return False

    def _resolve_defined_ns(ns: str, cur_ns: str) -> str | None:
        if ns in defined_ns_names:
            return ns
        if cur_ns:
            parts = cur_ns.split(".")
            for k in range(len(parts), 0, -1):
                cand = ".".join(parts[:k]) + "." + ns
                if cand in defined_ns_names:
                    return cand
        return None

    def _prune_open_block(b: Block) -> str:
        s = b.stripped.strip()
        if not s.startswith("open ") or s.startswith("open scoped ") or " in " in s or " renaming " in s or " hiding " in s:
            return b.text
        lines_out = []
        for raw_line in b.text.splitlines(keepends=True):
            ls = raw_line.strip()
            if not ls.startswith("open ") or ls.startswith("open scoped "):
                lines_out.append(raw_line)
                continue
            mp = _open_paren_re.match(raw_line.rstrip("\r\n"))
            if mp:
                prefix, ns, inside, trail = mp.groups()
                if _is_dead_ns(ns, b.ns_prefix):
                    continue
                rns = _resolve_defined_ns(ns, b.ns_prefix)
                if rns is not None:
                    dead_leaves = defined_ns_names[rns] - live_ns_names[rns]
                    kept_names = [x for x in inside.split() if x not in dead_leaves]
                    if not kept_names:
                        continue
                    lines_out.append(f"{prefix}{ns} ({' '.join(kept_names)}){trail}\n")
                else:
                    lines_out.append(raw_line)
                continue
            if "(" not in ls and ")" not in ls:
                toks = ls.split()
                if toks and toks[0] == "open":
                    # A trailing "in" scopes the open to the next command (#689).
                    # If every target dies, remove the whole prefix.
                    local_open = toks[-1] == "in"
                    targets = toks[1:-1] if local_open else toks[1:]
                    kept_ns = [ns for ns in targets if not _is_dead_ns(ns, b.ns_prefix)]
                    if not kept_ns:
                        continue
                    if local_open:
                        kept_ns.append("in")
                    indent = raw_line[:len(raw_line) - len(raw_line.lstrip())]
                    lines_out.append(f"{indent}open {' '.join(kept_ns)}\n")
                    continue
            lines_out.append(raw_line)
        return "".join(lines_out)

    for m, pm in parsed.items():
        if family_prefix and not m.startswith(family_prefix):
            continue
        fam = family_of(m)
        stats["total_modules"] += 1
        stats["total_bytes"] += pm.raw_bytes
        fam_stats[fam]["total_mods"] += 1
        fam_stats[fam]["total_bytes"] += pm.raw_bytes

        mod_decls = [idx for idx, b in enumerate(pm.blocks) if b.kind in ("decl", "effect")]
        mod_live_decls = [idx for idx in mod_decls if (m, idx) in live_decls]
        stats["total_decls"] += len(mod_decls)
        stats["live_decls"] += len(mod_live_decls)
        stats["dropped_decls"] += len(mod_decls) - len(mod_live_decls)
        fam_stats[fam]["total_decls"] += len(mod_decls)
        fam_stats[fam]["live_decls"] += len(mod_live_decls)

        for idx in mod_live_decls:
            if (m, idx) in kept_by_effect:
                stats["effect_kept_decls"] += 1
            if (m, idx) in kept_by_decide:
                stats["decide_kept_decls"] += 1

        if m not in emitted_mods:
            stats["dropped_modules"] += 1
            continue

        # Reconstruct shaken module text with forwarded imports and balanced scopes
        out_parts: list[str] = []
        seen_imps: set[str] = set()
        for idx, b in enumerate(pm.blocks):
            if b.kind == "import":
                imps = extract_imports(b.stripped)
                for imp in imps:
                    for target in forward_imports(imp):
                        if target != m and target not in seen_imps:
                            seen_imps.add(target)
                            out_parts.append(f"import {target}\n")
            elif b.kind in ("scope_open", "scope_close"):
                out_parts.append(b.text)
            elif b.kind == "context":
                out_parts.append(_prune_open_block(b))
            elif b.kind == "diag":
                if m in root_mods:
                    if root_decl_set is None:
                        out_parts.append(b.text)
                    else:
                        toks = b.stripped.split()
                        if len(toks) >= 3 and toks[2].split(".")[-1] in root_decl_set:
                            out_parts.append(b.text)
            elif b.kind in ("decl", "effect"):
                if (m, idx) in live_decls:
                    out_parts.append(b.text)

        shaken_txt = "".join(out_parts)
        shaken_sz = len(shaken_txt.encode("utf-8"))
        stats["live_modules"] += 1
        stats["shaken_bytes"] += shaken_sz
        fam_stats[fam]["live_mods"] += 1
        fam_stats[fam]["shaken_bytes"] += shaken_sz
        emitted_texts[m] = shaken_txt

    stats["saved_bytes"] = stats["total_bytes"] - stats["shaken_bytes"]
    stats["by_family"] = dict(sorted(
        fam_stats.items(),
        key=lambda kv: kv[1]["total_bytes"] - kv[1]["shaken_bytes"],
        reverse=True,
    ))
    return {"stats": stats, "emitted": emitted_texts, "live_mods": live_mods}


def main() -> int:
    set_memory_limit()
    p = argparse.ArgumentParser(description=__doc__)
    src_grp = p.add_mutually_exclusive_group(required=True)
    src_grp.add_argument("--git-ref", help="Git ref/SHA containing src/*.lean (read-only)")
    src_grp.add_argument("--src-dir", type=Path, help="Local src/ directory (read-only)")
    p.add_argument("--roots", nargs="+", required=True, help="Root module names")
    p.add_argument("--root-decls", nargs="*", help="Optional specific root declaration names")
    p.add_argument("--family", help="Optional module prefix to measure/emit (prototype mode)")
    p.add_argument("--out-dir", type=Path, help="Optional packaging output directory (never src/)")
    p.add_argument("--json", action="store_true", help="Print JSON summary")
    args = p.parse_args()

    if args.out_dir is not None:
        resolved = args.out_dir.resolve()
        if resolved == Path("src").resolve() or Path("src").resolve() in resolved.parents:
            print("ERROR: --out-dir must never point to src/", file=sys.stderr)
            return 2

    loader = SourceLoader(args.git_ref, args.src_dir)
    try:
        parsed = build_closure(loader, args.roots)
    finally:
        loader.close()

    res = shake(parsed, args.roots, args.root_decls, args.family)
    st = res["stats"]

    if args.out_dir is not None:
        out_src = args.out_dir / "src"
        out_src.mkdir(parents=True, exist_ok=True)
        for mod, txt in res["emitted"].items():
            dest = out_src / (mod.replace(".", "/") + ".lean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(txt, encoding="utf-8")

    if args.json:
        print(json.dumps(st, indent=2))
    else:
        pct_b = 100.0 * st["saved_bytes"] / st["total_bytes"] if st["total_bytes"] else 0.0
        pct_m = 100.0 * st["dropped_modules"] / st["total_modules"] if st["total_modules"] else 0.0
        pct_d = 100.0 * st["dropped_decls"] / st["total_decls"] if st["total_decls"] else 0.0
        print(f"Modules: {st['total_modules']} -> {st['live_modules']} (dropped {st['dropped_modules']}, -{pct_m:.1f}%)")
        print(f"Decls:   {st['total_decls']} -> {st['live_decls']} (dropped {st['dropped_decls']}, -{pct_d:.1f}%)")
        print(f"Bytes:   {st['total_bytes']:,} -> {st['shaken_bytes']:,} (saved {st['saved_bytes']:,} B = {st['saved_bytes']/1e6:.2f} MB / {st['saved_bytes']/1048576:.2f} MiB, -{pct_b:.1f}%)")
        print(f"Elab-kept decls (instances/@[simp]/syntax/etc.): {st['effect_kept_decls']:,}")
        print(f"Live decide/+kernel decls:                       {st['decide_kept_decls']:,}")
        print("\nTop families by bytes saved:")
        for fam, fs in list(st["by_family"].items())[:12]:
            sb = fs["total_bytes"] - fs["shaken_bytes"]
            print(f"  {fam:22s}: {fs['total_mods']:5d} -> {fs['live_mods']:5d} mods | {fs['total_bytes']/1e6:6.2f} -> {fs['shaken_bytes']/1e6:6.2f} MB (saved {sb/1e6:5.2f} MB)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
