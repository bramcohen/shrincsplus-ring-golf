"""Reprice proposed provider cuts on the RT-14b R1 member bodies."""
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parent))
import size_provider_overlap_2752 as old

SOURCE = "23bac364036feb0ddd7edc2f722462835f25f7e6"
PACKER = "9827e241a3f2d25f0b2534c849b8c5f6a145e379"
DECLS = ("certificate_reduced", "images2752", "images2752_signature", "images2752_bytes")


def blob(path):
    return subprocess.check_output(["git", "show", PACKER+":"+path])


def measure(base, pack):
    files = {}
    for path in sorted(base.rglob("*.lean")):
        module = ".".join(path.relative_to(base).with_suffix("").parts)
        if module.startswith("ShrincsGolf."):
            continue
        text = path.read_text()
        if module not in (old.ROOT, "Base85Codec2752"):
            text = pack.r3.pack_hex_literals(text)[0]
        files[module] = text
    files["Base85Codec2752"] = blob("src/Base85Codec2752.lean").decode()
    assert sum(len(s.encode()) for s in files.values()) == 52291726
    # R1 reads the sorted paths again after the codec is added.
    files = dict(sorted(files.items(), key=lambda p: Path(p[0].replace(".", "/")+".lean")))
    frozen = set(DECLS) | {"Alias29", "U2752", "images2752_certificate_of_inputs",
                           "images2752_certificate", "images2752_certificate_of_average",
                           "installed_completeness", "sub_completeness", "decodeNat",
                           "Uniform2752Certificate2752"}
    untouched = {"Base85Codec2752"} | {m for m in files if m.startswith("ShrincsGolf")}
    mapping = pack.r1.collect_rename_map(files, frozen, untouched)
    assert len(mapping) == 42335
    sizes = {}
    for m, s in files.items():
        names = {} if m == "Base85Codec2752" else mapping
        sizes[m] = pack.r1.minify_source(s, names, tighten_delims=True).encode()
    assert sum(map(len, sizes.values())) == 45097338
    return {m: len(pack.rp.HEADER.sub(b"", s)) for m, s in sizes.items()}


def analyze(edges, raw, bodies):
    def closure(roots, blocked=()):
        seen = set()
        todo = list(roots)
        while todo:
            m = todo.pop()
            if m not in seen and m not in blocked:
                seen.add(m)
                todo.extend(edges[m])
        return seen

    def row(name, nodes):
        print(name, len(nodes), sum(raw[m] for m in nodes), sum(bodies.get(m, 0) for m in nodes))

    full = closure(old.ROOTS)
    assert len(full) == 15507 and sum(raw.values()) == 63642480
    assert bodies.keys() - full == {"Base85Codec2752"}
    row("baseline", full)
    direct = "LateDirectChecked"
    keep = ["Uniform2752LateDirectLow345", "Uniform2752LateDirectLow6", old.NARROW]
    for name in ("H", "L", "B", "K", "C", "KC", "HLB", "HLBKC", "HBKC"):
        blocked = {m for c in name for m in old.PROVIDERS[c]}
        lost = full - closure(old.ROOTS, blocked)
        row(name, lost)
        if name == "HLBKC":
            for i in range(len(keep)+1):
                row("return"+str(i), lost - closure(keep[:i], blocked))
        if name == "HBKC":
            for entry in (direct, "Uniform2754ChainLateProofDpSharedRows"):
                blocked.add(entry)
                row("plus-"+entry, full - closure(old.ROOTS, blocked))
            row("plus-both-keep", full - closure([*old.ROOTS, old.NARROW], blocked))
    row("direct", full - closure(old.ROOTS, {direct}))
    keep_sign = ["Top2752KeygenTieFull", "SignLogCode2752", "SignLogOwnerRows2752",
                 "SignLogCapMomentLift2752", "SignLogCapReserveWitness2752",
                 "SignLogCapMeterPrice2752", "SignLogCapLowerSupply2752"]
    roots = [*old.ROOTS, *keep_sign]
    assert set(keep_sign) <= full
    assert not full.intersection({"Uniform2752CertificateOwnerWalk", "SignLogCapMomentTraceData2752",
                                  "SignLogCapMomentFreshConcrete2752", "SignLogCapMomentSharedConcrete2752"})
    o, w, p = "SignLogOwnerComplete2752", "Uniform2752CertificateWalk", "Uniform2752CertificatePrice"
    base = {m for group in old.PROVIDERS.values() for m in group}
    for keys in ((o,), (w,), (o, w), (o, w, p)):
        row("+".join(keys), full - closure(roots, keys))
    for label, extra in (("wide", []), ("stop", ["SignLogA5Stopped2752"]),
                         ("return", ["SignLogA5FirstReturn2752"]),
                         ("owner", ["SignLogS11Owner2752", "SignLogCapWalkInit2752"])):
        signer = full - closure(roots+extra, {o, w})
        row(label, signer)
        row(label+"-with-five", full - closure(roots+extra, base | {o, w}))
        row(label+"-with-keeps", full - closure(roots+extra+keep, base | {o, w}))

    def name(suffix):
        result, = [m for m in full if m.endswith(suffix)]
        return result

    total = name("OutsideTripleOwnerKeepTotal")
    price = name("OutsideTripleEdgePrice")
    cell = name("OutsideTripleInteriorCell")
    ledger = name("ChainRimLedger")
    sharp = name("OutsideTripleSharpTotal")
    shift = name("JointShiftDeck")
    assert [m for m in full if total in edges[m]] == [name("ChainRimPostLagLoad")]
    narrow = closure([price, cell, ledger])
    assert sharp not in narrow and name("OutsideTripleMajorGate") in narrow
    assert all(name(s) in narrow for s in ("FinalBalance21", "OrdinaryHistoryOther",
               "OrdinaryHistorySplitThree", "OutsideTripleResidualSplit", "OutsideTripleBalance"))
    for label, extra, initial in (("current", [], set()), ("five", [], base),
                                  ("retained", keep, base)):
        starts = list(old.ROOTS) + extra
        here = closure(starts, initial)
        lag = starts + [price, cell]
        t = here - closure(lag, initial | {total})
        d = here - closure(starts, initial | {shift})
        both = here - closure(lag, initial | {shift, total})
        row(label+"-lag", t)
        row(label+"-deck", d)
        row(label+"-both", both)
        row(label+"-interaction", both - t - d)
        row(label+"-sharp", here - closure(lag+[sharp], initial | {total}))
    # Restore one existing dependency of naturalChecked at a time.
    lag = list(old.ROOTS) + keep + [price, cell]
    here = closure(list(old.ROOTS) + keep, base)
    shared = (here - closure(lag, base | {shift, total})) & closure(lag, base | {total})
    shared &= closure(list(old.ROOTS) + keep, base | {shift})
    deps = []
    for suffix in ("JointShiftLite", "JointOwnerBookMenu", "JointShiftRoll", "JointShiftRow"):
        restore = name("ChainRadiusProof"+suffix)
        deps.append(restore)
        after = closure(lag+[restore], base | {shift, total})
        row("restore-"+suffix, here - after)
        assert shared & after == (set() if suffix == "JointShiftRoll" else shared)
    row("restore-all", here - closure(lag+deps, base | {shift, total}))
    whole = name("SmallPinWhole")
    window = name("ChainCompactWindowPrice")
    assert [m for m in full if whole in edges[m]] == [window]
    assert name("ChainCompactWindowShift") in edges[window]
    parents = {m: [] for m in full}
    for m in full:
        for dep in edges[m]:
            parents[dep].append(m)
    downstream, todo = set(), [window]
    while todo:
        m = todo.pop()
        if m not in downstream:
            downstream.add(m)
            todo.extend(parents[m])
    assert len(downstream) == 655
    import decl_shake as shake
    loader = shake.SourceLoader(SOURCE, None)
    try:
        loader.available_modules()
        for m in sorted(downstream):
            text = shake.strip_comments_and_strings(loader.read(m))
            assert not re.search(r"\b(wholePrice|widthRate)\b", text)
            assert len(re.findall(r"\bLeftAt\b", text)) == (2 if m == window else 0)
    finally:
        loader.close()
    for label, extra, initial in (("current", [], set()), ("retained", keep, base)):
        starts = list(old.ROOTS) + extra
        here = closure(starts, initial)
        lag = starts + [price, cell]
        cut = initial | {total, whole}
        single = here - closure(starts, initial | {whole})
        pair = here - closure(lag, cut)
        row(label+"-whole", single)
        row(label+"-lag-whole", pair)
        row(label+"-lag-whole-shared", pair & shared)
        assert pair & shared == pair - single - (here - closure(lag, initial | {total}))
        masks = name("DestinationJointMasks")
        dom = name("DestinationDominate")
        row(label+"-lag-whole-masks", here - closure(lag+[dom], cut | {masks}))
    for test in ("Uniform2752FinalPProductCell", "Uniform2752FinalPProductRankBridge",
                 "Uniform2752FinalPProductStepsR"):
        nodes = {m for m in full if m.startswith(test) and
                 (not test.endswith("Cell") or re.fullmatch(r"[0-9]+_[0-9]+Step.*", m[len(test):]))}
        row(test, nodes)
        print("survive", len(nodes & bodies.keys()))


def main():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name in ("tools/pack2752", "tools/decl_shake", "generators/MinSyntaxR1",
                     "generators/Base85PackR3", "generators/ReaderPack41"):
            path = root / (name+".py")
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(blob(name+".py"))
        sys.path.insert(0, str(root / "tools"))
        import pack2752
        subprocess.run([sys.executable, "-IB", str(root / "tools/decl_shake.py"),
                        "--roots", *old.ROOTS, "--root-decls", *DECLS, "--out-dir",
                        str(root / "r4"), "--json", "--git-ref", SOURCE],
                       stdout=subprocess.DEVNULL, check=True)
        old.PIN = SOURCE
        analyze(*old.inventory(), measure(root / "r4/src", pack2752))


if __name__ == "__main__":
    main()
