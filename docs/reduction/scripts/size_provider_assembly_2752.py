"""Check if the certificate assembly restores dependencies of proposed cuts."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).parent))
import size_provider_overlap_2752 as old

BASE = "6c4b9025e86ca74709ea88e0232226e6e2f048dc"
ASSEMBLY = "f4be0e7c7d188f72d4ea3e762abd622598564c67"
MERGED = "55825476eb0e94c8eb4397d5776ecb05d858cb6f"


def graph(pin):
    old.PIN = pin
    return old.inventory()


def main():
    tree = subprocess.check_output(["git", "merge-tree", "--write-tree", BASE, ASSEMBLY],
                                   text=True).strip()
    assert tree == MERGED
    before, raw = graph(BASE)
    after, sizes = graph(tree)
    assert before.keys() <= after.keys()
    added = after.keys() - before.keys()
    touched = {m for m in before if before[m] != after[m]}
    walk = "Uniform2752CertificateWalk"
    bridge = "Uniform2752CertificateOwnerWalk"
    assert touched == {old.ROOT, walk, "Uniform2752CertificatePrice"}
    deleted = {(m, n) for m in touched for n in set(before[m]) - set(after[m])}
    assert deleted == {(old.ROOT, walk)}
    assert bridge in after[old.ROOT] and walk in after[bridge] and bridge in added
    assert all(n in added for m in touched for n in set(after[m]) - set(before[m]))
    exits = {n for m in added for n in after[m] if n in before}
    print("added", len(added), sum(sizes[m] for m in added))
    print("existing", len(before), sum(sizes[m]-raw[m] for m in before))
    print("exits", len(exits))

    def name(suffix):
        m, = [m for m in before if m.endswith(suffix)]
        return m

    def lost(edges, banned):
        live, todo = set(), list(old.ROOTS)
        while todo:
            m = todo.pop()
            if m not in live and m not in banned:
                live.add(m)
                todo.extend(edges[m])
        return edges.keys() - live

    blocked = set().union(*old.PROVIDERS.values())
    blocked.update(name(s) for s in (
        "Uniform2752S1bCheckFast", "ChainWarmFour", "JointShiftDeck",
        "OutsideTripleOwnerKeepTotal", "SmallPinWhole", "JointOwnerGrid22",
        "SourceWalkGrid2752", "JointShiftLightJoined"))
    blocked.add("LateDirectChecked")
    assert blocked <= before.keys()
    gone = lost(before, blocked)
    assert gone == lost(after, blocked)
    assert not gone & (exits | touched)
    print("blocked", len(blocked), "removed", len(gone))

    paths = subprocess.check_output(
        ["git", "diff-tree", "-r", "--no-renames", "--name-only", BASE, tree, "--", "src"],
        text=True).splitlines()
    changed = {p[4:-5].replace("/", ".") for p in paths if p.endswith(".lean")}
    heavy = lost(before, set(old.PROVIDERS["H"]))
    assert changed & gone == changed & heavy
    print("changed", len(changed & gone), sum(sizes[m]-raw[m] for m in changed & gone))
    for m in sorted(changed & gone):
        print(m)


if __name__ == "__main__":
    main()
