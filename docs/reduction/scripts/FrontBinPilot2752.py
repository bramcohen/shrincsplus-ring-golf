"""Emit one BinsData4 variant outside the source tree for queue staging."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess

BASE = 'ba77e73e238c6e12f276bce4e08786de37de61dc'
NAME = 'Uniform2752InteriorBandSieveBinsData4'
ROOT = Path(__file__).resolve().parents[3]
EXPECTED = {
    'plain': '0da31f9541023445fcbf9b406f84979a8f73e6e9c3995bacd6afd85e5cffb4fd',
    'BF': '2061add69910252aa18f5f6e9aac86541e3a66d9d77b3131d36452e03b6bcda4',
    'BP2': '9307f5dbb0d9cb995d25abf402add9d90168ed42c65787bb1b92acd04976992a',
}


def encode(m, e, lows, store):
    fields = [(102*4+3*m+e, 12), (len(lows), 8)]
    for low, series in lows:
        fields.extend([(low, 8), (len(series), 5)])
        for c, v in series:
            fields.append((c, 5))
            if store:
                fields.extend([(v.bit_length(), 8), (v, v.bit_length())])
    word = 0
    for val, width in reversed(fields):
        assert 0 <= val < 1 << width
        word = (word << width) + val
    return word


def decode(word, store, columns):
    def get(b):
        nonlocal word
        word, x = divmod(word, 1 << b)
        return x

    i, t = divmod(get(12), 102)
    assert i == 4
    m, e = divmod(t, 3)
    lows = []
    for _ in range(get(8)):
        low = get(8)
        series = []
        for _ in range(get(5)):
            c = get(5)
            v = get(get(8)) if store else (columns[m, e, c] >> (288*low)) % 2**288
            series.append((c, v))
        lows.append((low, series))
    assert word == 0
    return m, e, lows


def reader(store):
    count = """let b := (x >>> 5) % 256
    let v := (x >>> 13) % (2 ^ b)
    let rest := x >>> (13 + b)""" if store else """let v := fieldAt 288 (rowN 4 m e c) low
    let rest := x >>> 5"""
    return """open Uniform2752InteriorBandSieveBinsPack Uniform2752InteriorBandSievePacked

private noncomputable def readSeries (m e low : Nat) :
    Nat → Nat → List (Nat × Nat) × Nat
  | 0, x => ([], x)
  | n+1, x =>
    let c := x % 32
    """ + count + """
    let r := readSeries m e low n rest
    ((c, v) :: r.1, r.2)

private noncomputable def readLows (m e : Nat) :
    Nat → Nat → List (Nat × List (Nat × Nat)) × Nat
  | 0, x => ([], x)
  | n+1, x =>
    let low := x % 256
    let s := readSeries m e low ((x >>> 8) % 32) (x >>> 13)
    let r := readLows m e n s.2
    ((low, s.1) :: r.1, r.2)

private noncomputable def readKey (x : Nat) :
    Nat × Nat × List (Nat × List (Nat × Nat)) :=
  let tag := (x % 4096) % 102
  let m := tag / 3
  let e := tag % 3
  (m, e, (readLows m e ((x >>> 12) % 256) (x >>> 20)).1)

noncomputable def rows : Rows := List.map readKey [
"""


def generate(variant):
    text = subprocess.check_output(['git', 'show', f'{BASE}:src/{NAME}.lean'], cwd=ROOT).decode()
    if variant == 'plain':
        return text.encode()
    pre, data = text.split('noncomputable def rows : Rows :=')
    expr, tail = data.split('theorem good00')
    original = literal_eval(expr.strip())
    store = variant == 'BF'
    cols = {}
    for m, e, lows in original:
        for low, pairs in lows:
            for c, v in pairs:
                k = m, e, c
                cols[k] = cols.get(k, 0) + (v << (288*low))
    words = [encode(*row, store) for row in original]
    assert len(words) == len(set(w % 4096 for w in words)) == 84
    assert [decode(w, store, cols) for w in words] == original
    body = ',\n'.join('  '+hex(w) for w in words)
    return (pre + reader(store) + body + ']\n\ntheorem good00' + tail).encode()


def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    for name in ('plain', 'BF', 'BP2'):
        data = generate(name)
        digest = sha256(data).hexdigest()
        print(name, len(data), digest)
        assert EXPECTED[name] == digest
        if args.out:
            path = args.out.resolve() / name / (NAME+'.lean')
            if path.is_relative_to(ROOT):
                raise ValueError('choose a directory outside this checkout')
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open('xb') as f:
                f.write(data)


if __name__ == '__main__':
    main()
