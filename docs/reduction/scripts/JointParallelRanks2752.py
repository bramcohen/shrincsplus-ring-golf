"""Compare lane counts with all scalar loss counts in the four books."""
import sys
from pathlib import Path
from itertools import groupby

sys.path.insert(0, str(Path('docs/reduction/scripts').resolve()))
import Uniform2754WorkerThreeEarlyWords as W

for book, (name, n) in enumerate(W.BOOKS):
    z = int(W.re.search(r"^def " + name + r" : Nat := 0x([0-9a-f]+)$",
                        W.alphabet(), W.re.M)[1], 16)
    u = ((1 << (16*n)) - 1) // 65535
    cols = [z >> (4*j) & (15*u) for j in range(4)]
    helpers = W.words(book)
    runs = 0
    digest = 0
    for w, run in groupby(z >> (16*i) & 65535 for i in range(n)):
        target = tuple(w >> (4*j) & 15 for j in range(4))
        assert len(list(run)) == helpers[target]
        masks = [u]
        for col, t in zip(cols, target):
            less = (u*(15+t) - col) >> 4 & u
            masks += [m & less for m in masks]
        counts = [m % 65535 for m in masks]
        assert counts == W.losses(target, helpers)
        digest += sum(counts)
        runs += 1
    print(name, n, runs, runs*16, digest)
