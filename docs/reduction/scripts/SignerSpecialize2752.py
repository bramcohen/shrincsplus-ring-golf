"""Static tests of two proof specializations in the frozen signer manifest."""
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from SignerTerminal2752 import read_blobs
from SignerSpacing2752 import DIRECT, ALIASES, TOKENS

manifest, names, windows = map(Path, sys.argv[1:4])
assert sha256(manifest.read_bytes()).hexdigest() == (
    'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce')
assert sha256(windows.read_bytes()).hexdigest() == (
    'de5afe7718468d6440280763fea42531db5e17733a00855ca9300b0488194315')
names_text = names.read_text()
labels = {n: short for line in names_text.splitlines() if line.startswith('label ')
          for _, m, n, short, count in [line.split()]}
assert sha256(names_text.encode()).hexdigest() == (
    '327ca0f3daa4748a103daec05655318653712703dabecf403faaf94c6268e50d')
assert len(labels) == 4500
group = {m: int(g[1:]) for line in windows.read_text().splitlines() for g, *ms in [line.split()]
         for m in ms}
rows = {oid: m for line in manifest.read_text().splitlines() for role, m, oid, n in [line.split()]
        if role != 'extra'}
src = {rows[oid]: text for oid, text in read_blobs(rows)}


def charge(block):
    text = re.sub(r'/-.*?-/|--[^\n]*', '', block, flags=re.S)
    text = DIRECT.sub(lambda m: ALIASES[TOKENS[m[1]]], text)
    text = re.sub(r"[\w']+", lambda m: labels.get(m[0], m[0]), text)
    return len(''.join(text.split()).encode())


def theorem(module, name):
    text = src[module].split('theorem ' + name + ' ', 1)[1]
    statement, proof = text.split(':= by', 1)
    return statement, re.split(r'^(?:theorem |#print |end )', proof, maxsplit=1, flags=re.M)[0]


def scan(tag, name):
    return theorem('Top2752Scan' + tag, name)


def any_mode(statement):
    return statement.replace('(mode : s.getReg .x7 = 0)', '{md : Word} (mode : s.getReg .x7 = md)').replace(
        't.pc = TopCombine.loc b 159', 't.pc = HT3.Matched.destination b md')


tip, tp = scan('Tip', 'tip_step')
pair, pp = scan('Pair', 'pair_step')
ta, _ = scan('AnyMode', 'tip_any')
pa, ap = scan('AnyMode', 'pair_any')
idx, _ = scan('PairIdx', 'pair_idx')
assert any_mode(tip) == ta and any_mode(pair) == pa
assert '2 * HT3.Frames.capacity' not in pa and idx.count('2 * HT3.Frames.capacity') == 2
assert 't.getReg .x8 = slotAt j es.length' in idx and 'e.li = li ∧ e.ri = ri' in idx
weak = idx.replace('{cc : Nat} (hc : (lists j).toNat + 32 * cc ≤ 2^24)', '')
weak = weak.replace('(joinLR j) cc', '(joinLR j) (capAt j)').replace('es.length < cc', 'es.length < capAt j')
weak = weak.replace('2 * HT3.Frames.capacity', 'HT3.Frames.capacity')
weak = weak.replace('t.getReg .x8 = slotAt j es.length ∧', '').replace('e.li = li ∧ e.ri = ri ∧', '')
weak = weak.replace('Inserted s t j cc', 'Inserted s t j (capAt j)')
assert weak.split() == pa.split()
print('scan proofs', *map(charge, (tp, pp, ap)), 'net', sum(map(charge, (tp, pp, ap))) - 4096)

old, new = 'SignLogA5Rows2752', 'SignLogRingReadTrace2752'
st, _ = theorem(old, 'descendStamped')
logged, _ = theorem(new, 'descendLogged')
assert st.rstrip() + ' ∧ DescentLog h d k s u' == logged.rstrip()
removed = src[old].split('private structure TracedBoth', 1)[1].split('theorem descendStamped', 1)[0]
todo, seen = [new], set()
while todo:
    m = todo.pop()
    if m in seen or m not in src:
        continue
    seen.add(m)
    todo.extend(re.findall(r'^import (\w+)', src[m], re.M))
assert old not in seen
late = {m for m in seen if group[m] > group[old]}
print('earlier', len(late), sum(len(src[m].encode()) for m in late), sorted(late))
print('descent', charge(removed), 'net', charge(removed) - 4096)

def defs(m, kind):
    return [line for line in src[m].splitlines() if line.startswith(tuple('def '+k+' ' for k in kind))]


parts = ['limit', 'output', 'stop', 'advance']
assert defs('SignLowerInstall', parts) == defs('SignLogHeapInstall2752', parts)
assert len(defs('SignLowerInstall', parts)) == 4
for m in ['SignLowerFrames', 'SignLogHeapFrames2752']:
    assert 'def lists (l : Layer) : Nat → Word\n  | 0 => 0xc0000\n  | j+1 => advance l j (lists l j)' in src[m]


def caps(m, j):
    schedule = src[m].split('def schedule (', 1)[1].split('def modulus', 1)[0]
    arms = re.split(r'  \| \.ht[012] =>', schedule)[1:]
    assert len(arms) == 3
    for arm in arms:
        assert 'else (0,0)' in arm
        yield next((int(n) for end, n in re.findall(r'if j < (\d+) then \(\d+,(\d+)\)', arm)
                    if j < int(end)), 0)


bound = 0
for j in range(1984):
    maxcap = next(n for limit, n in [(8, 11800), (32, 1250), (128, 350), (512, 105), (1984, 9)]
                  if j < limit)
    for m in ['SignLowerRows', 'SignLogHeapRows2752']:
        for count, n in zip([1024, 1984, 1024], caps(m, j), strict=True):
            assert n <= maxcap and (not 2 <= j < count or n > 0)
    bound += maxcap
assert 0xc0000 + 72*bound <= 0xfcf000
print('arena', bound, 0xc0000 + 72*bound, 0xfcf000 - 0xc0000 - 72*bound)

if len(sys.argv) > 4:
    folder = Path(sys.argv[4])
    for m in ['SignLowerRange', 'SignLogHeapRange2752']:
        assert src[m].encode() == (folder / (m + '.lean')).read_bytes()
        assert (folder / (m + '.olean')).exists()
        log = (folder / (m + '.log')).read_text()
        assert not re.search(r'sorryAx|error[:(]', log)
        print(m, re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys', log))
