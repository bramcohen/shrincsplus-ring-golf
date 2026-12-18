"""Compact the decimal table of Uniform2754OutsideTripleInteriorPacked with compactNat%. Run from trade2755.

Usage: python3 -B Uniform2753ArchiveInteriorGen.py OUTDIR
Rewrites every decimal literal of at least 20 digits into `(compactNat% "…")` when that is shorter,
and adds `import Uniform2754ChainFootprintCompactNat`. `compactNat%` elaborates to the identical Nat
literal (`mkNatLit`), so packedLookup, packedPaths, packedOK and interiorPacked are unchanged as terms.
Each encoding is checked to decode back in Python before it is used. Also writes
OUTDIR/Uniform2753ArchiveInteriorAudit.lean, one `example : (D : Nat) = compactNat% "E" := by rfl`
per replaced literal, so the kernel certifies the substitution using only the CompactNat module.
Writes OUTDIR/Uniform2754OutsideTripleInteriorPacked.lean and prints bytes.
"""
import re, sys
from pathlib import Path
import Uniform2754ChainFootprintCompactNat as cn

NAME = 'Uniform2754OutsideTripleInteriorPacked'
DEC = re.compile(r'(?<![\w.])([0-9]{20,})(?![\w])')

def main():
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    src = Path(NAME + '.lean').read_text(encoding='utf-8').replace('\r\n', '\n')
    audit, cache = [], {}

    def sub(m):
        d = m.group(1)
        if d not in cache:
            x = int(d)
            e = cn.encode(x)
            assert cn.decode(e) == x
            alt = f'(compactNat% "{e}")'
            cache[d] = alt if len(alt) < len(d) else d
            if cache[d] != d:
                audit.append(f'example : ({d} : Nat) = compactNat% "{e}" := by rfl')
        return cache[d]

    body = DEC.sub(sub, src)
    if body != src:
        body = 'import Uniform2754ChainFootprintCompactNat\n' + body
    (out / (NAME + '.lean')).write_text(body, encoding='utf-8', newline='\n')
    (out / 'Uniform2753ArchiveInteriorAudit.lean').write_text(
        'import Uniform2754ChainFootprintCompactNat\nset_option maxRecDepth 100000\n'
        + '\n'.join(audit) + '\n', encoding='utf-8', newline='\n')
    print('literals replaced', len(audit), 'bytes', len(src.encode()), '->', len(body.encode()),
          'saved', len(src.encode()) - len(body.encode()))

if __name__ == '__main__':
    main()
