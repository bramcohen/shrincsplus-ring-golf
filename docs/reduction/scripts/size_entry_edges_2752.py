"""Partition newly reached sources by the first edge out of certificate modules."""
from collections import defaultdict
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from build import header_imports

OLD = "d0ca06802b07280b18ce766a646182f8749ce02b"
NEW = "d18d47357077370a020087c78821087c92325d07"
ROOT = "Uniform2752CertificateReduced"


def graph(ref, root, *additional):
    tree = subprocess.check_output(["git", "ls-tree", "-r", ref, "src"], text=True)
    blobs = {}
    for line in tree.splitlines():
        info, path = line.split("\t", 1)
        mod = path[4:-5].replace("/", ".")
        if path.endswith(".lean") and mod.split(".")[0] != "ShrincsGolf":
            blobs[mod] = info.split()[-1]
    edges, sizes = {}, {}
    todo = [root, *additional]
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        while todo:
            mod = todo.pop()
            if mod in edges:
                continue
            proc.stdin.write((blobs[mod] + "\n").encode())
            proc.stdin.flush()
            size = int(proc.stdout.readline().split()[2])
            data = proc.stdout.read(size)
            assert proc.stdout.read(1) == b"\n"
            sizes[mod] = size
            edges[mod] = [m for m in header_imports(data.decode()) if m in blobs]
            todo.extend(reversed(edges[mod]))
        proc.stdin.close()
    return edges, sizes


def walk(edges, skip=None):
    owners = {}
    todo = [(ROOT, None)]
    while todo:
        mod, label = todo.pop()
        if mod in owners:
            continue
        owners[mod] = label
        for dep in reversed(edges[mod]):
            edge = (mod, dep)
            if edge != skip:
                todo.append((dep, label or (None if dep.startswith("Uniform2752Certificate") else edge)))
    return owners


def main():
    old, raw = graph(OLD, "SignLogCompleteAssembly2752")
    new, sizes = graph(NEW, ROOT)
    print("old", len(old), sum(raw.values()), "new", len(new), sum(sizes.values()))
    growth = new.keys() - old.keys()
    print("added", len(growth), sum(sizes[m] for m in growth))
    owners = walk(new)
    groups = defaultdict(list)
    for mod in sorted(growth):
        groups[owners[mod]].append(mod)
    for label, mods in sorted(groups.items(), key=lambda row: -sum(sizes[m] for m in row[1])):
        cut = new.keys() - walk(new, label).keys()
        print(" -> ".join(label or ["certificate"]), len(mods), sum(sizes[m] for m in mods),
              len(cut), sum(sizes[m] for m in cut))
    if len(sys.argv) > 1:
        with Path(sys.argv[1]).open("w") as out:
            for mod in sorted(growth):
                print(*(owners[mod] or ("certificate", "-")), mod, sizes[mod], sep="\t", file=out)


if __name__ == "__main__":
    main()
