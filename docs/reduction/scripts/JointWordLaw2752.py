"""Direct Resolves truth table against all four CoreCheck profile literals."""
import ast
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path('docs/reduction/scripts').resolve()))
import Uniform2754WorkerThreeEarlyWords as W


def cell(lowers, start, required):
    result = [0, 0]
    for turns in range(16):
        centered = False
        wins = 0
        for i in range(4):
            centered |= i == start
            if centered and (turns & (1 << i) or not lowers & (1 << i)):
                wins |= 1 << i
            if turns & (1 << i):
                centered = False
        if not required & wins:
            result[int(centered or start == 4)] += 1
    return result


table = {(m,r,s):cell(m,r,s) for m,r,s in product(range(16),range(5),range(16))}
source = Path("src/Uniform2752InteriorBandCoreCheck.lean").read_text().splitlines()
for book in range(4):
    alphabet = W.words(book)
    n = sum(alphabet.values())
    actual = [Counter() for _ in range(16)]
    for a, mult in alphabet.items():
        hist = Counter()
        for b, count in alphabet.items():
            mask = sum(1 << i for i in range(4) if b[i] < a[i])
            hist[mask] += count
        for s in range(16):
            key = tuple(tuple(sum(c*table[m,r,s][h] for m,c in hist.items())
                              for h in range(2)) for r in range(5))
            actual[s][key] += mult
    line = next(x for x in source if x.startswith(f"noncomputable def prof{book} :"))
    raw = ast.literal_eval(line.split(" := ")[1])
    assert len(raw) == 16 and actual == W.profiles(book)
    for s, entries in enumerate(raw):
        expected = Counter()
        for key, mult in entries:
            expected[tuple(key)] += mult
        assert actual[s] == expected and sum(expected.values()) == n
    print(book, "pairs", n*n, "distinct words", len(alphabet),
          "profile keys", sum(map(len,actual)), "literal bytes", len(line.encode()))
