"""Count reachable source bytes at each RP-1 step on the assembled certificate."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from build import header_imports

BASE = "b3f589989ca68a78ae6d4afb5d27879095531070"
STAGES = [
    ("control", "f490388a8905af3ce8f8badea8637b0502dc5871"),
    ("lag", "1775d3c2a031559f508fa7c3ffe8e26ecc79e8a6"),
    ("warm", "13fc94fdb7998037f7a5b0d66fddc5a321a1cbac"),
    ("deck", "105c9621bd4499eb9dff1a04dc8a41ca0b2776b0"),
    ("owner", "78a223ddf7eae23988c1766494e487535c6a4eaf"),
    ("forward", "57c116f11863ef524ab23052be5f1b4208eb47a2"),
    ("lane", "d10bd99adc528c817349c5aa4d09cf933b449b6c"),
    ("sum", "0d4585651805757f487a9153d3dc6232970bc6a0"),
    ("rim", "9016e1756c17d8729bb82883a879a02b7c47cee1"),
    ("values", "6b701cfe5232bfffaf0531237486db42ace897b7"),
    ("low", "9e222c91ca42e6ec69a8d804cfa31f3c4dae6bbd"),
    ("late", "d495f8e9472d8c28cd465693013f74269a6f9bc1"),
]
ROOTS = ["Uniform2752CertificateReduced", "Images2752"]
WATCH = ["Uniform2754OutsideTripleOwnerKeepTotal", "Uniform2752ChainWarmFour",
         "Uniform2754ChainRadiusProofJointShiftDeck", "Uniform2754ChainRadiusProofJointMonotone"]


def closure(blobs, read, skip=(), omit=()):
    todo = ROOTS.copy()
    sizes = {}
    while todo:
        m = todo.pop()
        if m not in sizes and m not in omit:
            sizes[m], deps = read(blobs[m])
            todo.extend(d for d in deps if d in blobs and (m, d) not in skip)
    return sizes


def main():
    cache = {}
    previous = None
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as reader:
        def read(oid):
            if oid not in cache:
                reader.stdin.write((oid+"\n").encode())
                reader.stdin.flush()
                header = reader.stdout.readline().split()
                assert header[:2] == [oid.encode(), b"blob"]
                size = int(header[2])
                src = reader.stdout.read(size)
                assert reader.stdout.read(1) == b"\n"
                cache[oid] = size, tuple(header_imports(src.decode()))
            return cache[oid]

        for tag, pin in STAGES:
            tree = subprocess.check_output(["git", "merge-tree", "--write-tree", BASE, pin], text=True).strip()
            files = subprocess.check_output(["git", "ls-tree", "-r", tree, "src"], text=True)
            blobs = {}
            for line in files.splitlines():
                info, path = line.split("\t", 1)
                if (path.endswith(".lean") and path != "src/ShrincsGolf.lean"
                        and not path.startswith("src/ShrincsGolf/")):
                    blobs[path[4:-5].replace("/", ".")] = info.split()[-1]
            sizes = closure(blobs, read)
            print(tag, tree, len(sizes), sum(sizes.values()), *(int(m in sizes) for m in WATCH))
            if previous is not None:
                lost = previous.keys() - sizes.keys()
                added = sizes.keys() - previous.keys()
                changed = sum(sizes[m]-previous[m] for m in sizes.keys() & previous.keys())
                print("delta", len(lost), sum(previous[m] for m in lost),
                      len(added), sum(sizes[m] for m in added), changed,
                      sum(sizes.values())-sum(previous.values()))
            if tag == "forward":
                deck = WATCH[2]
                value = deck+"Value"
                parents = sorted(m for m in sizes if deck in read(blobs[m])[1])
                print("parents", *parents)
                for m in parents:
                    after = closure(blobs, read, skip={(m, deck)})
                    print("detach", m, len(sizes)-len(after), sum(sizes.values())-sum(after.values()))
                for target in (deck, value):
                    after = closure(blobs, read, omit={target})
                    print("omit", target, len(sizes)-len(after), sum(sizes.values())-sum(after.values()),
                          int(deck in after), int(value in after))
                shift = deck.removesuffix("Deck")
                for suffix in ("DeckValue", "Row", "Roll", "ForwardPrice"):
                    m = shift+suffix
                    parents = sorted(n for n in sizes if m in read(blobs[n])[1])
                    print("imports", suffix, *parents)
                for suffixes in [("Deck", "DeckValue"), ("Deck", "DeckValue", "ForwardPrice"),
                                 ("Deck", "DeckValue", "Row", "Roll")]:
                    after = closure(blobs, read, omit={shift+s for s in suffixes})
                    print("block", "+".join(suffixes), len(sizes)-len(after), sum(sizes.values())-sum(after.values()))
            if tag == "low":
                prefix = "Uniform2754ChainRadiusProofJointShift"
                for suffix in ("Deck", "DeckValue", "Row", "Roll", "ForwardPrice"):
                    target = prefix + suffix
                    print("low-imports", suffix,
                          *sorted(m for m in sizes if target in read(blobs[m])[1]))
                for targets in [("Uniform2752RetainAssembly",), ("Uniform2752LocalFourM1",),
                                ("Uniform2752LocalFourNatural",), (prefix+"Joined",),
                                ("Uniform2752LocalFourNatural", prefix+"Joined")]:
                    after = closure(blobs, read, omit=set(targets))
                    print("low-omit", *targets, len(sizes)-len(after),
                          sum(sizes.values())-sum(after.values()),
                          *(int(prefix+s in after) for s in
                            ("Deck", "DeckValue", "Row", "Roll", "ForwardPrice")))
            if tag in ("low", "late"):
                port = "Uniform2752LatePort"
                lows = ("Uniform2752LateDirectLow345", "Uniform2752LateDirectLow6")
                cap = "Uniform2752LateCap"
                for m in (port, *lows, cap):
                    print(tag, "parents", m, int(m in sizes),
                          *sorted(q for q in sizes if m in read(blobs[q])[1]))
                for targets in (lows, (port,), (port, *lows)):
                    after = closure(blobs, read, omit=set(targets))
                    print(tag, "detach", *targets, len(sizes)-len(after),
                          sum(sizes.values())-sum(after.values()),
                          *(int(m in after) for m in (*lows, cap)))
            previous = sizes
        reader.stdin.close()


if __name__ == "__main__":
    main()
