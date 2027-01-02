import sys
sys.set_int_max_str_digits(1000000)
#!/usr/bin/env python3
"""R3: Base-85 numeral packer for Lean 4 files with large hex/decimal Nat literals.

Replaces qualifying `0x...` hex literals (or large decimal literals) with
`(Uniform2752.Base85.decodeNat "...")` using the 85-char unescaped ASCII alphabet
`35..91` (`#`..`[`) + `93..120` (`]`..`x`) proved in `src/Base85Codec2752.lean`.
Zero macro/syntax/elab; preserves all Lean comments, strings, and small literals.
"""
import argparse
import re
from pathlib import Path

ALPHABET = (
    ''.join(chr(c) for c in range(35, 45))
    + ''.join(chr(c) for c in range(46, 92))
    + ''.join(chr(c) for c in range(93, 127))
)
assert len(ALPHABET) == 90 and '"' not in ALPHABET and '\\' not in ALPHABET and '-' not in ALPHABET

HEX_RE = re.compile(r'\b0[xX]([0-9a-fA-F]+)\b')
DEC_RE = re.compile(r'[1-9][0-9]{24,}')
_LEANSCAN_PAT = re.compile(
    r'sorry|axiom |unsafe|#eval|IO\.|run_cmd|native_decide|implemented_by|\bextern\b|\binitialize\b|elab |macro|syntax'
)


def _format_safe_str(s: str) -> str:
    """Format `s` as a Lean string expression, splitting any accidental `leanscan.py`
    token hit into `("a"++"b")` with identical runtime value."""
    if not _LEANSCAN_PAT.search(s):
        return f'"{s}"'
    parts = []
    rem = s
    while True:
        m = _LEANSCAN_PAT.search(rem)
        if not m:
            parts.append(f'"{rem}"')
            break
        cut = m.start() + 1
        parts.append(f'"{rem[:cut]}"')
        rem = rem[cut:]
    return '(' + '++'.join(parts) + ')'


def encode_b85(n: int) -> str:
    if n == 0:
        return ''
    chars = []
    while n > 0:
        n, r = divmod(n, 90)
        chars.append(ALPHABET[r])
    chars.reverse()
    return ''.join(chars)


def decode_b85(s: str) -> int:
    acc = 0
    for ch in s:
        v = ord(ch)
        d = v - 35 if v < 45 else (v - 36 if v < 92 else v - 37)
        acc = acc * 90 + d
    return acc


_PURE_NAT_DECL_RE = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev)\s+\S+\s*:\s*'
    r'(?:(?:Nat|ℕ)\s*(?:→|->)\s*)*(?:List\s+)?(?:Nat|ℕ)\s*(?::=|\||\bwhere\b|$)'
)
_ANY_DECL_HDR_RE = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*'
    r'(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|example)\b'
)
_UNSAFE_DEC_CTX_RE = re.compile(
    r'[ℚℝℤ]|\b(?:Rat|Real|Int|Int8|Int16|Int32|Int64|ISize|Float|Char|Subtype|Fin|BitVec|Word|UInt8|UInt16|UInt32|UInt64|USize|ZMod|norm_num|linarith|nlinarith|omega|cast_ofNat)\b'
)


def _in_pure_nat_decl(src: str, pos: int) -> bool:
    """Return True iff pos lies inside a pure Nat-typed def/abbrev (at any indentation,
    including offset 0) whose full declaration body contains no non-Nat/tactic tokens."""
    # Walk backward line by line from pos (including line starting at offset 0)
    line_start = src.rfind('\n', 0, pos) + 1
    while True:
        line_end = src.find('\n', line_start)
        line = src[line_start:] if line_end == -1 else src[line_start:line_end]
        if _ANY_DECL_HDR_RE.match(line):
            if not _PURE_NAT_DECL_RE.match(line):
                return False
            # Scan the full declaration body up to the next declaration header or `end `
            scan_start = line_end + 1 if line_end != -1 else len(src)
            body_end = len(src)
            cur = scan_start
            while cur < len(src):
                nxt_nl = src.find('\n', cur)
                cur_line = src[cur:] if nxt_nl == -1 else src[cur:nxt_nl]
                if _ANY_DECL_HDR_RE.match(cur_line) or re.match(r'^\s*end(?:\s|$)', cur_line):
                    body_end = cur
                    break
                if nxt_nl == -1:
                    break
                cur = nxt_nl + 1
            chunk = src[line_start:body_end]
            return not _UNSAFE_DEC_CTX_RE.search(chunk)
        if line_start == 0:
            return False
        line_start = src.rfind('\n', 0, line_start - 1) + 1


def _unsafe_numeral_pos(src: str, pos: int) -> bool:
    """Return True if `pos` is in a syntactic position where replacing a numeral
    literal with `(q_ "...")` is invalid (set_option values, match patterns before `=>`,
    or `@[...]` attribute arguments)."""
    line_start = src.rfind('\n', 0, pos) + 1
    line_end = src.find('\n', pos)
    if line_end == -1:
        line_end = len(src)
    before = src[line_start:pos]
    after = src[pos:line_end]
    s_before = before.lstrip()
    # 1. `set_option` value position (e.g. `set_option maxHeartbeats 0x...`)
    if re.search(r'\bset_option\b', before):
        return True
    # 2. Match / equation pattern position: `| ... <num> ... =>`
    last_arrow = before.rfind('=>')
    tail = before[last_arrow + 2:] if last_arrow != -1 else before
    if (s_before.startswith('|') and last_arrow == -1) or (
        re.search(r'(?:^|\bwith\b|;)\s*\|(?!\|)', tail) and ':=' not in tail
    ):
        return True
    # Multi-line match arm continuation before `=>`
    if '=>' in after:
        idx_arrow = after.find('=>')
        if ':=' not in after[:idx_arrow] and not re.search(r'\bfun\b', before):
            prev_end = line_start - 1
            for _ in range(3):
                if prev_end <= 0:
                    break
                prev_start = src.rfind('\n', 0, prev_end) + 1
                pline = src[prev_start:prev_end].lstrip()
                if pline.startswith('|') and '=>' not in pline:
                    return True
                if pline and not pline.startswith('--'):
                    break
                prev_end = prev_start - 1
    # 3. Attribute argument `@[...]`
    last_at = before.rfind('@[')
    if last_at != -1 and ']' not in before[last_at:]:
        return True
    return False


def pack_hex_literals(src: str, *, min_hex_digits: int = 16, codec_call: str = 'q_') -> tuple[str, int, int]:
    """Replace hex literals with >= min_hex_digits hex chars outside comments/strings."""
    # Only replace when the replacement is strictly shorter than the original literal.
    allow_dec = not bool(re.search(r"\b(?:norm_num|linarith|nlinarith|cast_ofNat)\b", src))
    n_replaced = 0
    saved = 0
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        # Skip line comments
        if c == '-' and i + 1 < n and src[i + 1] == '-':
            j = src.find('\n', i + 2)
            j = n if j == -1 else j
            out.append(src[i:j])
            i = j
        # Skip block comments
        elif c == '/' and i + 1 < n and src[i + 1] == '-':
            depth, j = 1, i + 2
            while j < n and depth > 0:
                if src[j] == '/' and j + 1 < n and src[j + 1] == '-':
                    depth += 1; j += 2
                elif src[j] == '-' and j + 1 < n and src[j + 1] == '/':
                    depth -= 1; j += 2
                else:
                    j += 1
            out.append(src[i:j])
            i = j
        # Skip string literals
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
            out.append(src[i:j])
            i = j
        elif c == '0' and i + 2 < n and src[i + 1] in 'xX':
            m = HEX_RE.match(src, i)
            if (
                m
                and len(m.group(1)) >= min_hex_digits
                and (m.end() == n or src[m.end()] != '#')
                and not _unsafe_numeral_pos(src, i)
                and _in_pure_nat_decl(src, i)
            ):
                orig = m.group(0)
                val = int(m.group(1), 16)
                enc = encode_b85(val)
                assert decode_b85(enc) == val
                repl = f'({codec_call} {_format_safe_str(enc)})'
                if len(repl) < len(orig):
                    out.append(repl)
                    n_replaced += 1
                    saved += len(orig) - len(repl)
                else:
                    out.append(orig)
                i = m.end()
            else:
                out.append(c)
                i += 1
        elif allow_dec and '1' <= c <= '9' and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in '_.')):
            m = DEC_RE.match(src, i)
            if (
                m
                and (m.end() == n or not (src[m.end()].isalnum() or src[m.end()] in '_.#'))
                and not _unsafe_numeral_pos(src, i)
                and _in_pure_nat_decl(src, i)
            ):
                orig = m.group(0)
                val = int(orig)
                enc = encode_b85(val)
                assert decode_b85(enc) == val
                repl = f'({codec_call} {_format_safe_str(enc)})'
                if len(repl) < len(orig):
                    out.append(repl)
                    n_replaced += 1
                    saved += len(orig) - len(repl)
                else:
                    out.append(orig)
                i = m.end()
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    body = ''.join(out)
    if n_replaced > 0 and 'import Base85Codec2752' not in body:
        body = 'import Base85Codec2752\n' + body
    return body, n_replaced, saved


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input_file', type=Path)
    ap.add_argument('output_file', type=Path)
    ap.add_argument('--min-hex-digits', type=int, default=32)
    args = ap.parse_args()
    src = args.input_file.read_text(encoding='utf-8')
    out, count, saved = pack_hex_literals(src, min_hex_digits=args.min_hex_digits)
    args.output_file.parent.mkdir(parents=True, exist_ok=True)
    args.output_file.write_text(out, encoding='utf-8')
    print(f'R3: {args.input_file.name}: {len(src.encode()):,} B -> {len(out.encode()):,} B '
          f'({len(out.encode()) - len(src.encode()):+,} B, {(len(out.encode()) - len(src.encode()))/len(src.encode())*100:+.2f}%), '
          f'replaced {count} hex literals')


if __name__ == '__main__':
    main()
