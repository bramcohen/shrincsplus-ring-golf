"""Static family inventories and dense interior shard dimensions, without imports."""
from collections import Counter
from pathlib import Path
import re
import subprocess

MAIN = "9b5586cc323edc13f7acf9ece4db75b94dcc9767"
SOURCE = "16e20263b66ee82e459e610b0eb725df6083e9d2"
HISTORY = "5efba78c46dc99bd6c11ecb556441fc361e9cede"
ROOT = Path(__file__).resolve().parents[3]


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def family(rev, group, prefixes):
    rows = [x for x in git("ls-tree", "-rl", rev, "src").splitlines()
            if x.endswith(".lean") and x.split("\t")[1][4:].startswith(prefixes)]
    print(group, len(rows), sum(int(x.split("\t")[0].split()[-1]) for x in rows))


def inventory():
    family(MAIN, "late", ("LateDirect", "Uniform2754ChainLateProof",
                           "Uniform2754LateProduct", "Uniform2752LatePort"))
    family(MAIN, "fold", ("LowBalance2752", "Uniform2752LocalFourHM1"))
    family(MAIN, "retained", ("Retain", "Uniform2752WalkGuard", "Uniform2752Retain"))
    family(SOURCE, "source", ("Source",))
    family(MAIN, "interior", ("Uniform2752Interior",))
    family(HISTORY, "history", ("Uniform2752InteriorParam", "Uniform2752InteriorHistory"))


MENU = ((), (4,), (2, 6), (1, 3, 7), (1, 2, 4, 8), (1, 2, 3, 6, 12))
W = (29, 8) + (5,) * 10


def profile(j, triple):
    work = Counter(cases=1)
    pending = 0
    for b in reversed(range(11)):
        flags = 4 if b == 10 else 2 ** min(3, b)
        local = 2 * sum(j < t <= j + (2 if triple else 6) for t in range(4*b, 4*b+4))
        entries = flags * W[b] * W[b+1]
        work["stored"] += (1 + local) * entries
        work["visited"] += (1 + local + pending) * entries
        if b == j // 4:
            work["mix"] += flags * W[b] * 13
            pending = 0
        else:
            pending += local
    assert pending == 0
    return work


def measure():
    text = git("show", MAIN + ":src/Uniform2752InteriorBandPlan.lean")
    pattern = r"\| ([012]), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)"
    pairs = re.findall(pattern, text)
    assert len(pairs) == 75
    shards = []
    for k, q, first, second in pairs:
        k, q = int(k), int(q)
        cases = []
        for triple, raw in enumerate((first, second)):
            for j in range(5-k if triple else 1, 28):
                key = int(raw,16) // 6**j % 6
                for _ in range(1 + sum(x < q for x in MENU[key])):
                    cases.append(profile(j, triple))
        for start in range(0, len(cases), 100):
            batch = sum(cases[start:start+100], Counter())
            shards.append(((k,q,start),batch))
    print("shards",len(shards))
    total = sum((w for _,w in shards),Counter())
    print("total",sorted(total.items()))
    print("pilot",sorted(dict(shards)[0,21,0].items()))
    for item in ("stored","visited","mix","bytes"):
        def size(w):
            return (w["stored"]*6 + w["mix"])*128 if item == "bytes" else w[item]
        key,w = max(shards,key=lambda pair: size(pair[1]))
        print(item,key,size(w))
    print("dense products",total["visited"]*9+total["mix"]*2)


if __name__ == "__main__":
    inventory()
    measure()
