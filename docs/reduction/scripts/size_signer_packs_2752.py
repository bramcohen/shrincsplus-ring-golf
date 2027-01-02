"""Check a whole-package size forecast against within-pack R1 body shares."""
from contextlib import redirect_stdout
from fractions import Fraction
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parent))
import size_signer_joint_2752 as j


def calibrate(edges, groups, lengths, total):
    def reach(add=(), blocked=(), detach=False):
        todo = list(j.CONTROL | j.ALT) + list(add)
        visited = set()
        while todo:
            m = todo.pop()
            if m in visited or m in blocked:
                continue
            visited.add(m)
            todo.extend(n for n in edges[m] if not (detach and m == j.WITNESS and n == j.FIRST))
        return visited

    full = reach()
    five = set().union(*j.inventory.old.PROVIDERS.values())
    split = five | {"Uniform2752S1bCheckFast"}
    more = ["Uniform2752"+s for s in ("RetainedFrontWalkFast", "RetainedFrontUnivMenuAll",
                                       "RetainedFrontMenuBridge", "FrontSplit")]
    def unique(suffix):
        m, = (m for m in full if m.endswith(suffix))
        return m

    broad = split | {unique(s) for s in ("OutsideTripleOwnerKeepTotal", "ChainWarmFour", "JointShiftDeck")}
    warm_keep = more + [unique("OutsideTripleEdgePrice"), unique("OutsideTripleInteriorCell")]
    sets = {k: full - reach(blocked=j.inventory.old.PROVIDERS[k]) for k in "HLBKC"}
    core = full - reach(blocked=five)
    sets["shared"] = core - set.union(*sets.values())
    front = full - reach(more, split)
    sets["front"] = front - core
    sets["warm"] = (full - reach(warm_keep, broad)) - front
    rates = dict(zip(sets, [125, 100, 130, 130, 125, 130, 125, 200]))
    keep = j.KEEP + [j.PRICE]
    blocked = {j.OWNER, j.WALK}
    signer = full - reach(keep, blocked, True)
    def log(name):
        return "SignLog"+name+"2752"

    selected = log("A5Selected")
    retain = keep + [log(n) for n in ("S11Complete", "A5Tail", "RetainedIssueBoot",
                                      "RetainedBankStopped", "S11Outer")]
    retain += [m for m in edges[selected] if m not in (log("RingReadSeek"), log("A5Induction"))]
    cut = blocked | {selected, log("RetainedPayment")}
    choices = {"signer": signer}
    for label, extra in [("payment", []), ("machine", [log("InstalledMachine")]),
                         ("owner", [log("S11Owner")])]:
        choices[label] = full - reach(retain + extra, cut, True)
        assert choices[label] <= signer
    assert sum(map(len, sets.values())) == len(set.union(*sets.values())) == 5259
    assert not signer & set.union(*sets.values())

    sizes = {m: b for group in groups for m, b in group.items()}
    assert len(sizes) == sum(map(len, groups)) and len(groups) == len(lengths)
    print("helpers", len(groups), len(sizes), sum(sizes.values()), sum(lengths), total - sum(lengths))
    def price(nodes):
        body = sum(sizes.get(m, 0) for m in nodes)
        estimate = Fraction()
        whole = mixed = 0
        for group, n in zip(groups, lengths):
            included = sum(b for m, b in group.items() if m in nodes)
            if not included:
                continue
            weight = sum(group.values())
            if included == weight:
                whole += n
            else:
                mixed += n
            estimate += Fraction(n * included, weight)
        return body, whole, mixed, estimate

    values = {}
    for key, nodes in (sets | choices).items():
        body, whole, mixed, estimate = price(nodes)
        print(key, len(nodes), body, whole, mixed, estimate // 1, body * 39940970 // 45235803)
        values[key] = estimate
    for key, nodes in choices.items():
        total_cut = set.union(*sets.values()) | nodes
        assert price(total_cut)[3] == sum(values[k] for k in sets) + values[key]
        projected = sum(values[k]*rates[k] for k in sets) + values[key]*150
        gross = projected // 200
        print("joint-"+key, gross, 33554432 - total + gross - 3920000)


def main():
    tree = subprocess.check_output(["git", "merge-tree", "--write-tree", j.BASE, j.CERT], text=True).strip()
    assert tree == j.TREE
    gitdir = subprocess.check_output(["git", "rev-parse", "--absolute-git-dir"], text=True).strip()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name in ("tools/pack2752.py", "tools/decl_shake.py", "generators/MinSyntaxR1.py",
                     "generators/Base85PackR3.py", "generators/ReaderPack41.py",
                     "generators/PackScopeCoalesceR5c.py", "generators/PackAdjacentOpensR5.py",
                     "generators/PostShortenNamesR6.py", "src/Base85Codec2752.lean"):
            path = root / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(j.inventory.blob(name, j.PACKER))
        sys.path.insert(0, str(root / "tools"))
        import pack2752 as pack
        import decl_shake

        roots = j.CONTROL | j.ALT
        loader = decl_shake.SourceLoader(tree, None)
        try:
            parsed = decl_shake.build_closure(loader, list(roots))
        finally:
            loader.close()
        edges = {m: [d for d in p.imports if d in parsed] for m, p in parsed.items()}
        del parsed

        groups = []
        plan = pack.rp.make_plan
        rename = pack.r1.collect_rename_map

        def observe(bodies, imports, **kwargs):
            members, ends = plan(bodies, imports, **kwargs)
            groups.extend({m: len(bodies[m]) for m in g} for g in members)
            return members, ends

        def freeze_certificate(files, frozen, untouched):
            return rename(files, frozen - set(sum(j.ALT.values(), [])), untouched)

        pack.rp.make_plan = observe
        pack.r1.collect_rename_map = freeze_certificate
        out = root / "venue"
        os.environ["GIT_DIR"] = gitdir
        sys.argv = ["pack2752.py", "--mode", "s2", "--git-ref", tree, "--roots", *roots,
                    "--root-decls", *sum(roots.values(), []), "--venue-cert-decl",
                    "Uniform2752Certificate2752.certificate_reduced", "--emit-venue",
                    "--post-shorten-names", "--out-dir", str(out)]
        with (root / "stages").open("w") as stream, redirect_stdout(stream):
            pack.main()
        lengths = [(out / "ShrincsGolfCandidate" / (pack.rp.entry(i)+".lean")).stat().st_size
                   for i in range(len(groups))]
        total = sum(p.stat().st_size for p in out.rglob("*") if p.is_file())
        print("venue", total)
        calibrate(edges, groups, lengths, total)


if __name__ == "__main__":
    main()
