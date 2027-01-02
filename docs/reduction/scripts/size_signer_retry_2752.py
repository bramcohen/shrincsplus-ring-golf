"""Price the actual-cover and retry suppliers under the Alt signer cut."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
import size_signer_joint_2752 as joint


def analyze(edges, roots, raw, bodies):
    def module(name):
        return ("Reader" if name == "MenuStart" else "SignLog") + name + "2752"

    def reach(extra=(), block=(), detach=False):
        todo = list(roots) + list(extra)
        seen = set()
        while todo:
            m = todo.pop()
            if m in seen or m in block:
                continue
            seen.add(m)
            todo.extend(n for n in edges[m] if not (detach and m == joint.WITNESS and n == joint.FIRST))
        return seen

    keep = joint.KEEP + [joint.PRICE]
    blocked = {joint.OWNER, joint.WALK}
    live = reach(keep, blocked, True)
    full = reach()
    signer = full - live
    assert len(signer) == 961 and sum(bodies.get(m, 0) for m in signer) == 3789645
    selected = module("A5Selected")
    pair = [module("RingReadSeek"), module("A5Induction")]
    other = [m for m in edges[selected] if m not in pair]
    assert len(other) == 6 and set(pair) <= set(edges[selected])
    assert {m for m in signer if selected in edges[m]} == {
        module("A5Edge"), module("RetainedBankSelected")}
    assert module("MenuStart") in edges[module("RetainedAtHit")]

    def row(label, extra, omit=()):
        after = reach(keep + extra, blocked | set(omit), True)
        assert live <= after <= full
        back = after - live
        lost = full - after
        price = sum(bodies.get(m, 0) for m in lost)
        margin = price * 3 * 39940970 // (4 * 45235803) - 1693087
        print(label, len(back), sum(raw.get(m, 0) for m in back),
              sum(bodies.get(m, 0) for m in back), price, margin)

    for name in ("A5Actual", "A5Stopped", "A5Retry", "A5Selected", "A5Startup",
                 "IndexedCover", "StageLocations", "TargetTail", "RetainedBankStopped"):
        row(name, [module(name)])
    outer = [module(n) for n in ("A5Tail", "RetainedIssueBoot", "RetainedBankStopped", "S11Outer")]
    for tag, extras in [("tail", [module("A5Tail")]), ("outer", outer),
                        ("installed", outer + [module("S11Installed")])]:
        for suffix, added in [("", []), ("-seek", pair[:1]), ("-induction", pair[1:]), ("-both", pair)]:
            row(tag+suffix, extras + other + added, [selected])
    for tag, extras in [("complete", ["S11Complete"]), ("owner", ["S11Owner"]),
                        ("init", ["S11Complete", "CapWalkInit"]), ("all", ["S11Owner", "CapWalkInit"])]:
        for boundary in ("RetainedIssue", "RetainedPayment", "RetainedAtHit", "MenuStart", ""):
            extra = [module(n) for n in extras] + outer + other
            omit = [selected] + ([module(boundary)] if boundary else [])
            row(tag+"-"+(boundary or "unchanged"), extra, omit)

    payment = [selected, module("RetainedPayment")]
    common = outer + other + [module("S11Complete")]
    # Compare boundaries at the same payment cut. The subset probes keep
    # the named suppliers, not the missing conversion to capped rows.
    for tag, names in [
        ("installed", ["InstalledRows"]),
        ("owner", ["InstalledOwner"]),
        ("both-numbers", ["InstalledOwner", "UpperNumber"]),
        ("machine", ["InstalledMachine"]),
        ("execution", ["UpperExecution"]),
        ("full", ["S11Owner"]),
        ("live", ["CapWalkLive"]),
        ("child-source", ["CapChildSource"]),
        ("child-prepared", ["CapChildOwnerPrepared"]),
        ("debit", ["CapChildDebitReadback"]),
    ]:
        supplies = common + [module(n) for n in names]
        row("rows-"+tag, supplies, payment)
        row("walk-"+tag, supplies + [module("CapWalkInit")], payment)
    for n in ("UpperExecution", "UpperReplay", "UpperBandMixed", "CapRowBoot", "CapRetain", "CapTopEnter"):
        row("replace-"+n, common + [module("S11Owner")], payment + [module(n)])


if __name__ == "__main__":
    joint.run([("alt", joint.CONTROL | joint.ALT)], analyze)
