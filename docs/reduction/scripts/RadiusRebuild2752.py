"""Check every rounded radius against the continuation and independent survivor rows."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from generators import CandidateProductRows as rows
from generators.CandidateProduct import block

pin = '6263f64d0'
pruned = {'6_16', '7_16', '8_16', '9_32', '10_32', '11_32', '26_32'}


def source(name):
    return (Path(sys.argv[1]) / f'{name}.lean').read_text()


def scalar_files(folder):
    for path in sorted(folder.glob('ProductScalar*Cuts2752*.lean')):
        if re.search(r'^def valT_[0-9]', path.read_text(), re.M):
            yield path


def survivor(sh):
    counts = Counter()
    for coeff, full, windows in rows.corners(sh):
        counts[rows.profile(rows.SHAPES[sh][2], full, windows, 0, rows.RATES[0])] += coeff
    return rows.survivors(counts, sh)


def literals(text):
    data = {}
    for line in text.splitlines():
        if z := re.fullmatch(r'  \| (\d+) =>', line):
            b = int(z[1])
        if z := re.fullmatch(r'      \| (\d+) =>', line):
            k = int(z[1])
        if z := re.fullmatch(r'          \| (\d+) => 0x([0-9a-f]+)', line):
            data[b, k, int(z[1])] = int(z[2], 16)
    return data


def evaluate(text, q):
    """Read the balanced natural comparison syntax, including both defaults."""
    tokens = iter(text.split(':=', 1)[1].split())

    def term():
        op = next(tokens)
        if op != 'if':
            value = int(op, 0)
            return lambda b, k: value
        assert next(tokens) == 'natLeBool'
        left = next(tokens)
        if left.startswith('('):
            assert left in ('(b', "(k'") and next(tokens) == '+' and next(tokens) == '1)'
            limit = int(next(tokens))
            def test(b, k):
                return (b if left == '(b' else k) + 1 <= limit
        else:
            variable = next(tokens)
            assert variable in ('b', "k'")
            def test(b, k):
                return int(left) <= (b if variable == 'b' else k)
        assert next(tokens) == 'then'
        yes = term()
        assert next(tokens) == 'else'
        no = term()
        return lambda b, k: (yes if test(b, k) else no)(b, k)

    table = term()
    assert next(tokens, None) is None
    return [table(b, k) for b in range(12) for k in range(q+1)]


def main():
    if not __debug__:
        raise ValueError("assertions required")
    tables = {sh: survivor(sh) for sh in (0, 1, 2, 4, 5)}

    total = Counter()
    digest = sha256()
    for path in scalar_files(Path(sys.argv[1])):
        tag = re.search(r'ProductScalar(\d+_\d+)Cuts2752', path.name)[1]
        if tag in pruned:
            continue
        q, u = map(int, tag.split('_'))
        text = path.read_text()
        tree = text.split('def valT_' + tag, 1)[1].split('theorem', 1)[0]
        # True branches visit high halves first in the generated balanced tree.
        vals = [int(z, 16) for z in reversed(re.findall(r'0x([0-9a-f]+)', tree))]
        assert vals == evaluate(tree, q), tag
        raw = source('Uniform2752FinalPProductCell' + tag + 'Defs')
        section = raw[raw.index('def rawRad'):raw.index('def radLeaf')]
        original = literals(section)
        rebuilt = {}
        for b in range(11):
            sh = block(b, u)[0]
            r = rows.SHAPES[sh][1]
            for k in range(9):
                for m in range(q-k+1 if sh else 1):
                    n = k + m
                    den = r * (16*r)**k * (32768*r)**m * 10000**n
                    terms = tables[sh][k, m]
                    assert len(terms) == n+1
                    value = sum(a * vals[(b+1)*(q+1)+i] * 12321**(n-i) * 10000**i
                                for i, a in enumerate(terms))
                    v = (value + den - 1)//den
                    if v:
                        rebuilt[b, k, m] = v
                    total.update(dots=1, terms=n+1)
        assert rebuilt == original, tag
        total.update(cells=1, nonzero=len(original), raw=len(section.encode()))
        for key, v in sorted(rebuilt.items()):
            digest.update(f'{tag} {key} {v}\n'.encode())
    assert total['cells'] == 33
    print(total, digest.hexdigest())


if __name__ == '__main__':
    main()
