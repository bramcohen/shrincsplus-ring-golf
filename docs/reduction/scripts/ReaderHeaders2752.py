"""Price adjacent leading theorem binders, after compact spacing."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ReaderNames2752 import excluded, sample

HEAD = re.compile(r"^(?:(?:private|protected) )*(?:theorem|lemma) ([\w'.]+)(?=\s|$)")
START = re.compile(r'^[^\s]')
CLOSE = {'(':')','[':']','{':'}','⦃':'⦄'}
SPACE = re.compile(r'(?<=[\w)\]}])( := | : |, )(?=[\w(])')


def prefix(block):
    text = ''.join(block)
    head = HEAD.match(text)
    if not head:
        return ()
    out = []
    i = head.end()
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        if text[i] not in CLOSE:
            break
        start = i
        stack = [CLOSE[text[i]]]
        i += 1
        while stack and i < len(text):
            x = text[i]
            if x == '"' or text[i:i+2] in ('--','/-',':='):
                return tuple(out)
            if x in CLOSE:
                stack.append(CLOSE[x])
            elif x in CLOSE.values() and stack.pop() != x:
                return tuple(out)
            i += 1
        if stack:
            break
        binder = text[start:i]
        if binder[0] != '[' and ':' not in binder:
            break
        out.append(binder)
    return tuple(out)


def rows(text):
    block = []
    for line in text.splitlines(keepends=True):
        if line.startswith('#print axioms '):
            continue
        if START.match(line):
            if block:
                yield prefix(block)
            block = []
        block.append(line)
    if block:
        yield prefix(block)


def choose(seq):
    best = [0]
    back = []
    for i,pre in enumerate(seq):
        pick = best[-1], i, (), 0
        for j in range(i-1,-1,-1):
            while pre and seq[j][:len(pre)] != pre:
                pre = pre[:-1]
            if not pre:
                break
            unit = sum(len(SPACE.sub(lambda m:m[0].strip(),b).encode()) for b in pre)
            inc = sum(len(b[1:b.find(':')].strip().encode())+1 for b in pre if ':' in b)
            gain = (i-j)*unit - len(pre) - 32 - inc
            if best[j]+gain > pick[0]:
                pick = best[j]+gain,j,pre,gain
        best.append(pick[0])
        back.append(pick[1:])
    end = len(seq)
    while end:
        j,pre,gain = back[end-1]
        if gain:
            yield j,end,pre,gain
        end = j


def main():
    digest = sha256()
    stats = Counter()
    for m,text in sample(sys.argv[1]):
        selected = not excluded(m)
        for j,end,pre,gain in choose(list(rows(text))):
            stats['gross'] += gain
            if not selected:
                continue
            stats.update(groups=1,theorems=end-j,net=gain)
            row = f'{m}\t{j}\t{end}\t{gain}\t{pre!r}\n'
            digest.update(row.encode())
            if '--rows' in sys.argv:
                print(row,end='')
    print(dict(stats),digest.hexdigest(),file=sys.stderr)


if __name__ == '__main__':
    main()
