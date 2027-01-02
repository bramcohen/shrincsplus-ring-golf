"""Separate historical shrincs_block timings from current import reachability."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_entry_edges_2752 import graph
from size_signer_joint_2752 import ALT, CONTROL

PILOT = "9c791a4b49c84a42a03b077bf1eec3339ac01834"
BEFORE = "e1c68838ba258e771e3325586e015ccac6b15418"
AFTER = "3281dac22abdc85f1f972015322b0b939fc94c59"
BUNDLE = "1aac672a7dab871296b68ac87e17e75f8b93ef83"
ASSEMBLY = "a3de52810c995471a211e27674f55ac94b77246e"
SIGNER = "SignLogCompleteAssembly2752"
TACTIC = "Alias29RvTactic"


def census(ref):
    lines = subprocess.check_output([
        "git", "grep", "-E", "-c", "^[[:space:]]*shrincs_block[[:space:]]",
        ref, "--", "src/*.lean",
    ], text=True)
    result = {}
    for line in lines.splitlines():
        pin, path, count = line.split(":")
        assert pin == ref
        result[path[4:-5].replace("/", ".")] = int(count)
    return result


def measure(ref, roots, calls):
    edges, _ = graph(ref, *sorted(roots))
    live = calls.keys() & edges.keys()
    print(ref[:10], "closure", len(edges), "callers", len(live),
          "sites", sum(calls[m] for m in live), "tactic", int(TACTIC in edges))
    return live, edges


if __name__ == "__main__":
    for pin in (PILOT, BEFORE, AFTER, BUNDLE, ASSEMBLY):
        calls = census(pin)
        print(pin[:10], "source", len(calls), sum(calls.values()))
        if pin in (BEFORE, AFTER):
            live, _ = measure(pin, {SIGNER}, calls)
            if pin == BEFORE:
                materialized = live
            else:
                assert not live
        if pin in (BUNDLE, ASSEMBLY):
            roots = set(CONTROL) | ({SIGNER} if pin == BUNDLE else set(ALT))
            live, edges = measure(pin, roots, calls)
            deps = edges.keys()
            assert not live and TACTIC not in deps
            print(pin[:10], "previous callers reached", len(materialized & deps))
            if pin == ASSEMBLY:
                reader = ["ReaderPopulation2752", "ReaderGridPPop2752",
                          "ReaderPopSuppliers2752", "Uniform2752ReaderGrid"]
                reader_edges, _ = graph(pin, *reader)
                print("reader covers", len(materialized & deps & reader_edges.keys()),
                      "others", len((materialized & deps) - reader_edges.keys()))

                remaining = (materialized & deps) - reader_edges.keys()
                todo = [dep for m in remaining for dep in edges[m]]
                children = set()
                while todo:
                    m = todo.pop()
                    if m not in children:
                        children.add(m)
                        todo.extend(edges[m])
                top = sorted(remaining - children)
                print("additional caller roots", len(top), "local dependencies",
                      len(children | remaining))
                for m in top:
                    print(m)
