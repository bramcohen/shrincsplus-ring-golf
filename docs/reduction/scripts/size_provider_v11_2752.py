"""Measure the v11 provider pools on the updated RT-14c bundle."""
from functools import partial
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_provider_v9_2752 import alternatives, inventory

PACKER = "d15ad81a7a489fc228010b4df17b6402d8bdc5db"
SOURCE = "084990a9ed812b6746b4a7ac81d6e46c04488efd"


def price_returns(edges, bodies, name, reach, row, roots, full, core, no_front, no_warm,
                  joint, support, lag, split, warm, keep):
    old = inventory.old

    pools = [full - reach(roots, set(old.PROVIDERS[k])) for k in "HLBKC"]
    shared = (full - core) - set.union(*pools)
    pools.extend([shared, core - no_front, core - no_warm])
    assert set.union(*pools) == full - joint
    assert sum(map(len, pools)) == len(full - joint)

    def size(nodes):
        return sum(bodies.get(m, 0) for m in nodes)

    entries = dict(zip("S36N", [name("Uniform2752SweepDonor"), *keep]))
    losses = {}
    for count in range(len(entries)+1):
        for keys in combinations(entries, count):
            extra = [entries[k] for k in keys]
            remain = full - reach(roots+support+lag+extra, split | warm)
            returned = (full - joint) - remain
            losses["".join(keys)] = returned
            print("restore-" + ("".join(keys) or "none"), size(remain),
                  *(size(pool & returned) for pool in pools))
    independent = [losses[k] for k in ("S", "36", "N")]
    assert set.union(*independent) == losses["S36N"]
    assert sum(map(len, independent)) == len(losses["S36N"])

    low, fees = name("Uniform2752LateDirectLow"), "LateDirectSixFees"
    assert edges[entries["3"]] == edges[entries["6"]] == [low, fees]
    base = roots + support + lag

    def returns(suppliers):
        return reach(base+suppliers, split | warm) - joint

    suppliers = edges[low] + [fees]
    together = returns(suppliers)
    assert losses["36"] == together | {low, entries["3"], entries["6"]}
    row("supplier-union", together)
    for m in suppliers:
        others = [n for n in suppliers if n != m]
        row("supplier-" + m, returns([m]))
        row("unique-" + m, together - returns(others))
    low_inputs = edges["LateDirectHigh"] + edges["LateDirectDirectory"]
    for m in low_inputs:
        row("input-" + m, returns([m]))

    port = edges[name("Uniform2752LatePort")]
    assert port == [entries["3"], entries["6"], "LateDirectChecked",
                    name("ChainLateProofDpWeightedCloseCore"),
                    name("Uniform2752LateProductFastDP"), name("Uniform2752LocalFourHM1Caps")]
    choices = {"weighted": port[3:], "close": port[3:4], "product": port[4:5],
               "local": port[5:], "sat": [name("ChainLateProofSatDirect")],
               "pooled": [name("ChainLateProofDpPooledCore")], "pair": port[:2],
               "checked": port[2:3], "fees": [fees], "high": ["LateDirectHigh"],
               "both": port[:3], "sweep": [entries["S"]], "narrow": [entries["N"]]}
    for m in edges[name("ChainLateProofDpPooledCore")]:
        choices[m] = [m]
        for dep in edges[m]:
            choices[dep] = [dep]
    for key, modules in choices.items():
        for tag, prior in [("port-", []), ("weighted-", port[3:])]:
            back = returns(prior+modules)
            print(tag+key, len(back), size(back), *(size(pool & back) for pool in pools))

    # Rewire the accounting import only in the residual graph.
    prefix = name("ChainPrefixProofPooledCore")
    final = name("ChainPrefixProofFinalCost")
    split_cell = name("ChainLateProofSplit")
    assert edges[prefix] == [final]
    rewrite = {prefix: [split_cell]}
    assert reach(base, split | warm, rewrite) == joint
    for key in ("pooled", "close", "product", "pair", "checked", "weighted", "sat"):
        modules = choices[key]
        before = returns(modules)
        live = reach(base + modules, split | warm, rewrite)
        after = live - joint
        assert after <= before
        row("thin-" + key, after)
        row("thin-saved-" + key, before - after)
        assert (final in live) == (key not in ("pooled", "close"))
        if key == "pooled":
            for m in sorted(after):
                print("thin-module", m, bodies.get(m, 0))

    dates = name("Uniform2754LateIncompleteDates")
    six = name("ChainPrefixProofOpenSix")
    open_core = name("Uniform2753OpenCore")
    assert edges[dates] == choices["pooled"] + [six, open_core]
    small_dates = {dates: choices["pooled"] + [open_core, name("ChainPrefixProofOpenEnd"),
                                               name("ChainPrefixProofOpenWeightedTrail")]}
    assert name("Uniform2753ResidualCore") in reach([open_core])
    for key, modules in [("dates", [dates]), ("product", port[4:5]), ("weighted", port[3:]),
                         ("all", port), ("direct", port[:3])]:
        before = returns(modules)
        alone = reach(base + modules, split | warm, small_dates) - joint
        live = reach(base + modules, split | warm, rewrite | small_dates)
        both = live - joint
        assert both <= alone <= before
        print("dates-" + key, size(before), size(alone), size(both), len(before-both),
              *(size(pool & (before-both)) for pool in pools))
        assert (final in live) == (key in ("direct", "all"))
        if key == "product":
            for suffix in ("Uniform2753PaidPacket", "ChainOrderedProofNative40",
                           "ChainOrderedProofNativeBits", "Uniform2753PacketFold",
                           "ChainOrderedProofNativeGroup"):
                assert name(suffix) in live

    # Conditional screen only. The six removed imports require extracted declarations.
    product = base + port[3:]
    blocked = split | warm
    change = rewrite | small_dates
    before = reach(product, blocked, change)
    boundary = {
        "Uniform2753PacketFold": ["ChainOrderedProofNativeGroup"],
        "Uniform2753PaidPacket": ["ChainOrderedProofNative40", "ChainOrderedProofNativeBits"],
        "Uniform2753ProfilePage": ["ChainOrderedProofNativeDominates", "ChainOrderedProofNativeTally"],
        "Uniform2753TableStart": ["ChainPrefixProofBeginning"],
    }
    sources = {m: [name(s) for s in targets] for m, targets in boundary.items()}
    limited = change.copy()
    for m, targets in sources.items():
        assert m in before and set(targets) <= set(edges[m])
        limited[m] = [n for n in edges[m] if n not in targets]
    core = reach(product, blocked, limited)
    removed = before - core
    assert core <= before and sources.keys() <= core
    row("native-all", removed)
    print("native-pools", *(size(removed & pool) for pool in pools))
    common = removed.copy()
    for m, targets in sources.items():
        for n in targets:
            back = reach(product+[n], blocked, limited) - core
            assert back <= removed
            row("native-return-" + n, back)
            common &= back
    row("native-common", common)
    for suffix in ("OrderedProofNativeRebid", "OrderedProofNativeForm", "OrderedProofExpansion",
                   "OrderedProofNative44", "OrderedProofNativeCompare", "PrefixProofRewind",
                   "PrefixProofNatGrid", "PrefixProofJoint", "PrefixProofReceipt"):
        row("native-keep-" + suffix, reach(product+[name("Chain"+suffix)], blocked, limited) - core)

    users = set(sources)
    while True:
        expanded = users | {m for m in core if users.intersection(limited.get(m, edges[m]))}
        if expanded == users:
            break
        users = expanded
    row("native-users", users)

    # Source spans include text up to the next declaration, without import headers.
    from decl_shake import SourceLoader
    import re
    selected = {
        "OrderedProofNativeForm": ["distance"],
        "OrderedProofNativeGroup": "Group grouped Offer slots menuAt feasible charge groups".split(),
        "OrderedProofNativeTally": "band bandEq centeredEq aged recentTag countAt Counts details tally".split(),
        "OrderedProofNative40": ["activePath"],
        "OrderedProofNative44": ["anchor"],
        "PrefixProofBeginning": ["beginning", "beginningEq", "rootCharge"],
    }
    starts = re.compile(r"(?m)^(?:(?:private|protected|noncomputable) )*"
                        r"(?:theorem|lemma|def|abbrev|structure|class|inductive) ([\w.']+)")
    source = SourceLoader(SOURCE, None)
    total = 0
    try:
        source.available_modules()
        for suffix, chosen in selected.items():
            m = name("Chain"+suffix)
            assert m in removed
            text = source.read(m)
            headers = list(starts.finditer(text))
            chunks = {}
            for i, match in enumerate(headers):
                decl = match.group(1).split(".")[-1]
                if decl in chosen:
                    assert decl not in chunks
                    end = headers[i+1].start() if i+1 < len(headers) else len(text)
                    chunks[decl] = len(text[match.start():end].encode())
            assert chunks.keys() == set(chosen)
            print("span-"+suffix, len(chunks), sum(chunks.values()))
            total += sum(chunks.values())
    finally:
        source.close()
    print("span-total", total)


if __name__ == "__main__":
    inventory.main(PACKER, SOURCE, partial(alternatives, combined=True, price_returns=price_returns))
