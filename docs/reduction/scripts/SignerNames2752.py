"""Price internal names on the post-bypass four-root modules at frozen bundle order."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import string
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from SignerTerminal2752 import blocks, PUBLIC, WORD, read_blobs
from SignerSpacing2752 import ALIASES, SKIP, uses

HEAD = re.compile(r"^(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev) "
                  r"(?:[\w']+\.)*([a-zA-Z][a-zA-Z0-9_]{5,})(?=\s|:)")
BIND = re.compile(r"(?:[(\[{]|\b(?:fun|intro|let|have|obtain) +)([A-Za-z][\w']{5,})\b")


def main(manifest, windows, terminal):
    assert sha256(manifest.read_bytes()).hexdigest() == (
        'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce')
    assert sha256(windows.read_bytes()).hexdigest() == (
        'de5afe7718468d6440280763fea42531db5e17733a00855ca9300b0488194315')
    groups = {m: label for line in windows.read_text().splitlines() for label, *ms in [line.split()]
              for m in ms}
    skip = set((HERE / 'SignerBypass2752.txt').read_text().split())
    removed = {(m, int(j), name) for line in terminal.read_text().splitlines()
               if line.startswith('candidate\t') for _, _, m, j, name, *_ in [line.split()]}
    assert len(removed) == 164
    rows = {oid: m for line in manifest.read_text().splitlines() for _, m, oid, n in [line.split()]}
    used, banned = set(), set()
    decls, local, prices = defaultdict(list), defaultdict(Counter), defaultdict(Counter)
    for oid, src in read_blobs(rows):
        m = rows[oid]
        used.update(WORD.findall(src))
        if m not in groups or m in skip:
            continue
        lines = src.splitlines(keepends=True)
        for name, start, body in blocks(lines.copy()):
            if (m, start, name) in removed:
                removed.remove((m, start, name))
                for i in range(start-1, start-1+len(body.splitlines())):
                    lines[i] = '\n'
        text = re.sub(r'/-.*?-/|--[^\n]*', '', ''.join(lines), flags=re.S)
        if '/-' in text or '-/' in text:
            continue
        for line in text.splitlines():
            if line.startswith('namespace '):
                banned.update(WORD.findall(line))
            if SKIP.search(line) or '"' in line or '`' in line:
                continue
            banned.update(BIND.findall(line))
            match = HEAD.match(line)
            if match:
                decls[match[1]].append(m)
            local[m].update(WORD.findall(line))
            for full, saved in uses(line):
                if not full.endswith(('.getReg', '.getMem')):
                    prices[groups[m]][full] += saved
    assert not removed
    banned.update(n.split('.')[-1] for n in ALIASES)
    choices = sorted((min(12, local[ms[0]][n]), n, ms[0]) for n, ms in decls.items()
                     if len(ms) == 1 and n not in banned and not PUBLIC.search(n))
    alphabet = string.ascii_letters + string.digits
    labels = ('y'+''.join(c) for k in (1, 2, 3) for c in product(alphabet, repeat=k))
    fresh = (label for label in labels if label not in used)
    head = other = 0
    for count, name, m in reversed(choices):
        label = next(fresh)
        delta = len(name)-len(label)
        head += delta
        other += (count-1)*delta
        if '--paths' in sys.argv:
            print('label', m, name, label, count)
    print('internal', len(choices), head, other, (head+other)//2)
    net = Counter()
    for group, counts in prices.items():
        for name, saved in counts.items():
            scope, decl = name.rsplit('.', 1)
            label = ALIASES[name]
            command = f'open {scope} renaming {decl} → {label}\n'
            gain = saved - len(command.encode())
            if gain > 0 and label not in used:
                net[name] += gain
                if '--paths' in sys.argv:
                    print('open', group, name, gain)
    print('opens', sum(net.values()), sum(net.values())//2, net.most_common())


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:4]))
