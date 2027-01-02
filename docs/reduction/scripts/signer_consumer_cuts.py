"""Price signer provider cuts against the RL-49 reader control."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

control = run_path(str(Path(__file__).with_name("reader_scalar_source.py")))
ROOTS = control["CONTROL"]
KEEP = [
    "Top2752KeygenTieFull", "SignLogCode2752", "SignLogOwnerRows2752",
    "SignLogCapMomentTraceData2752", "SignLogCapMomentLift2752",
    "SignLogCapReserveWitness2752", "SignLogCapMeterPrice2752",
    "SignLogCapLowerSupply2752", "SignLogCapMomentFreshConcrete2752",
]
OWNER = "SignLogOwnerComplete2752"
WALK = "Uniform2752CertificateOwnerWalk"
PRICE = "Uniform2752CertificatePrice"
WITNESS = "SignLogCapMomentWitness2752"
FIRST = "SignLogA5FirstReturn2752"


def main():
    d = control["load_shaker"]()
    d.set_memory_limit()
    base = d.SourceLoader(control["BASE"], None)
    cert = d.SourceLoader(control["CERT"], None)
    changed = control["OVERLAY"]

    class Sources:
        def available_modules(self):
            return base.available_modules() | changed

        def read(self, name):
            return (cert if name in changed else base).read(name)

    try:
        graph = d.build_closure(Sources(), list(ROOTS))
    finally:
        base.close()
        cert.close()
    emitted = d.shake(graph, list(ROOTS), sum(ROOTS.values(), []))["emitted"]
    sizes = {m: len(s.encode()) for m, s in emitted.items()}
    assert sum(sizes.values()) == 60472004
    assert FIRST in graph[WITNESS].imports

    def cut(blocked, detach=False, restore=()):
        todo = list(ROOTS) + KEEP + list(restore)
        seen = set()
        while todo:
            m = todo.pop()
            if m in seen or m in blocked:
                continue
            seen.add(m)
            todo.extend(i for i in graph[m].imports if i in graph
                        and not (detach and (m, i) == (WITNESS, FIRST)))
        lost = graph.keys() - seen
        return len(lost), sum(sizes.get(m, 0) for m in lost)

    assert cut([]) == (0, 0)
    rows = [cut(s) for k in (1, 2, 3) for s in combinations([OWNER, WALK, PRICE], k)]
    print("providers", *(f"{count}/{size}" for count, size in rows))
    pairs = [cut([], True), cut([OWNER], True), cut([OWNER, WALK], True)]
    for name in ("S11Owner", "OwnerPhysical", "RetainedWalk", "S11Installed", "A5FirstReturn"):
        pairs.append(cut([OWNER, WALK], True, ["SignLog" + name + "2752"]))
    pairs.append(cut([OWNER, WALK], True, ["SignLogS11Owner2752", "SignLogOwnerPhysical2752"]))
    pairs.extend(cut(["SignLog" + name + "2752"]) for name in ("A5Stopped", "BootComplete"))
    pairs.append(cut(["SignLogBootComplete2752"], False, ["SignLogBootOccupied2752"]))
    induction = "SignLogA5Induction2752"
    payment = "SignLogRetainedPayment2752"
    paired = [induction, payment]
    pairs.extend(cut(remove) for remove in ([induction], [payment], paired, paired + [WALK]))
    for name in ("A5BucketExit", "A5States", "RetainedRefusal"):
        for remove in ([induction], paired):
            pairs.append(cut(remove, restore=["SignLog" + name + "2752"]))
    print("variants", *(f"{count}/{size}" for count, size in pairs))


if __name__ == "__main__":
    main()
