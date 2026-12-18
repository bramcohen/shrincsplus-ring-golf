"""Compact the ChainPrefixProofTrace3U{16,32,64} tables with compactText%. Run from trade2755.

Usage: python3 -B Uniform2753ArchiveTraceGen.py OUTDIR
Each `def name : Fine × Pool | Fine | Pool := <literal>` body is replaced by `compactText% "<enc>"`
when shorter, where <enc> encodes `0x01 ++ utf8(body)` with the compactNat scheme. Every replacement is
checked to decode back to the original body byte for byte. compactText% re-parses and elaborates that
text in place, so the definitions elaborate to the same terms. Adds
`import Uniform2753ArchiveCompactText`; nothing else changes. Writes OUTDIR/<same name>.lean.
"""
import re, sys
from pathlib import Path
import Uniform2754ChainFootprintCompactNat as cn

DEF = re.compile(r'^(def \w+ : (?:Fine × Pool|Fine|Pool) := )(.*?)(?=^def |^theorem |\Z)', re.S | re.M)

def decode_text(e):
    b = cn.decode(e).to_bytes((cn.decode(e).bit_length() + 7) // 8, 'big')
    assert b[0] == 1
    return b[1:].decode('utf-8')

def main():
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    before = after = tables = 0
    for p in sorted(Path('.').glob('Uniform2754ChainPrefixProofTrace3U*.lean')):
        if not re.fullmatch(r'Uniform2754ChainPrefixProofTrace3U\d+\.lean', p.name):
            continue
        s = p.read_text(encoding='utf-8').replace('\r\n', '\n')
        parts, last = [], 0
        for m in DEF.finditer(s):
            body = m.group(2).rstrip('\n')
            tail = m.group(2)[len(body):]
            e = cn.encode(int.from_bytes(b'\x01' + body.encode('utf-8'), 'big'))
            assert decode_text(e) == body, f'round-trip failed in {p}'
            alt = f'compactText% "{e}"'
            parts.append(s[last:m.start(2)])
            if len(alt) < len(body):
                parts.append(alt + tail); tables += 1
            else:
                parts.append(m.group(2))
            last = m.end(2)
        parts.append(s[last:])
        body = ''.join(parts)
        if body != s:
            lines = body.split('\n')
            k = next(j for j, l in enumerate(lines) if not l.startswith('import '))
            lines.insert(k, 'import Uniform2753ArchiveCompactText')
            body = '\n'.join(lines)
        (out / p.name).write_text(body, encoding='utf-8', newline='\n')
        before += len(s.encode()); after += len(body.encode())
    ext = Path('Uniform2753ArchiveCompactText.lean').stat().st_size
    print('tables', tables, 'bytes', before, '->', after, '+ elaborator', ext, 'saved', before - after - ext)

if __name__ == '__main__':
    main()
