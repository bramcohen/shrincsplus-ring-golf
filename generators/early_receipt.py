"""Emit local gate, guard and transfer inputs and check them against a replay."""

import argparse
from collections import defaultdict
from pathlib import Path

from early_contraction import D, N, U, ceil, envelope, load, mm, run

BASE = "Uniform2754HighSourceOrderedEventOrdEarlyTests"


def option(i):
    return "none" if i is None else f"(some {i})"


def literal(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


class Receipt:
    def __init__(self, net):
        self.net = net
        self.names = []
        self.parts = {"nodes": [], "steps": [], "tests": []}
        self.inputs = []
        self.sites = []

    def var(self, name):
        i = len(self.names)
        if self.net.dom[i] != (3 if name[0] == "state" else 2):
            raise ValueError((i, name))
        self.names.append(name)
        return i

    def scope(self, kind, *args):
        ids = tuple(i for i in args if i is not None)
        j = len(self.inputs)
        if self.net.f[j][0] != ids or len(set(ids)) != len(ids):
            raise ValueError((j, ids, self.net.f[j][0]))
        self.inputs.append((kind, len(self.parts[kind])))
        return literal(
            f"({i},{str(self.net.dom[i] == 3).lower()})" for i in sorted(ids)
        )

    def forest(self, m, w, flag):
        occ = defaultdict(list)

        def visit(t, x, parent, start, path):
            if x == m.R[t]:
                return None
            children = [None, None]
            if t < 13:
                for k in (0, 1):
                    y = 2 * (x + int(w[t]) - k) % N
                    children[k] = visit(t + 1, y, x, start, path + (k,))
            b = flag.get((t, x))
            if b is None and children == [None, None]:
                return None
            i = self.var(("node", start, path))
            if b is not None:
                occ[t, x].append((parent, i))
            terminal = t == 13
            f = None if terminal else b
            scope = self.scope("nodes", i, *children, f)
            left, right = map(option, children)
            node = f"⟨{i},{left},{right},{option(f)},{str(terminal).lower()},{scope}⟩"
            self.parts["nodes"].append(f"({node},{m.E[t, x]})")
            return i

        arm = 0
        offset = int(w[:2], 2) * 64
        for j in range(-offset - 63, 256 - offset):
            x = (-2 * j) % N
            if j and x != m.R[8]:
                visit(8, x, None, arm, ())
                arm += 1
        for t in range(8, 13):
            for k in (0, 1):
                x = 2 * (m.R[t] + int(w[t]) - k) % N
                visit(t + 1, x, m.R[t], arm, ())
                arm += 1
        # Network construction visits children first. The proof traverses
        # each arm from its root, then its false and true subtrees.
        names = [name for name in self.names if name[0] == "node"]
        order = sorted(range(len(names)), key=names.__getitem__)
        indices = {old: new for new, old in enumerate(order)}
        self.parts["nodes"] = [self.parts["nodes"][j] for j in order]
        self.inputs = [
            (key, indices[j] if key == "nodes" else j) for key, j in self.inputs
        ]
        for (t, x), b in flag.items():
            root = m.R[t - 1]
            priority = any(2 * (root + int(w[t - 1]) - k) % N == x for k in (0, 1))
            ids = [i for _, i in occ[t, x]]
            banned = [i for parent, i in occ[t, x] if priority and parent != root]
            if t < 13:
                scope = self.scope("tests", b, *ids)
                self.sites.append((t, x))
                self.parts["tests"].append(
                    f"Guard.legal {scope} {b} {literal(ids)} {literal(banned)}"
                )
                continue
            for i in banned:
                scope = self.scope("tests", i)
                self.sites.append((t, x))
                self.parts["tests"].append(f"Guard.zero {scope} {i}")
            good = [i for i in ids if i not in banned]
            if len(good) < 3:
                self.equal(t, x, b, good)
                continue
            acc = good[0]
            for j, i in enumerate(good[1:], 2):
                z = b if j == len(good) else self.var(("carry", tuple(good[:j])))
                self.equal(t, x, z, [acc, i])
                acc = z

    def equal(self, t, x, z, xs):
        self.sites.append((t, x))
        scope = self.scope("tests", z, *xs)
        self.parts["tests"].append(f"Guard.equal {scope} {z} {literal(xs)}")

    def direct(self, m, flag):
        self.spans = []
        eye = [[U if i == j else 0 for j in range(3)] for i in range(3)]
        for t in range(11, 14):
            beta = ceil(m.B[t] * U, D)
            mat = eye
            spans = []
            start = 0
            prev = None
            count = 0
            for j in range(1, N):
                x = (m.R[t] + j) % N
                w = m.raw[t, x]
                v = ceil(w * beta, U)
                skip = mm(mat, [[U, w, 0], [0, 0, v], [U, 0, v]])
                b = flag.get((t, x))
                if b is None:
                    mat = skip
                    continue
                spans.append(f"⟨{start},{j - start - 1}⟩")
                start = j
                nxt = self.var(("state", t, count))
                count += 1
                hit = mm(mat, [[0, U, 0], [0, 0, beta], [0, 0, beta]])
                scope = self.scope("steps", prev, b, nxt)
                values = literal(y for a in (skip, hit) for row in a for y in row)
                self.parts["steps"].append(
                    f"⟨{option(prev)},{option(nxt)},some {b},{scope},coeff {values}⟩"
                )
                prev = nxt
                mat = eye
            spans.append(f"⟨{start},{N - start - 1}⟩")
            self.spans.append(literal(spans))
            scope = self.scope("steps", prev)
            values = literal(row[0] + row[2] for row in mat)
            self.parts["steps"].append(
                f"⟨{option(prev)},none,none,{scope},tailCoeff {values}⟩"
            )

    def order(self):
        keys = [(k, j) for k, part in self.parts.items() for j in range(len(part))]
        pos = {key: i for i, key in enumerate(keys)}
        leaves = {i: [pos[key]] for i, key in enumerate(self.inputs)}

        def emit(i, ids, table, kind, left, right):
            if kind == "end":
                self.ordering = leaves[i]
            elif kind == "join":
                leaves[i] = leaves[left] + leaves[right]
            else:
                leaves[i] = leaves[left]

        self.net.contract(self.net.order(), emit)
        if sorted(self.ordering) != list(range(len(self.net.f))) or len(
            self.names
        ) != len(self.net.dom):
            raise ValueError("incomplete layout")
        return self.ordering

    def label(self, name):
        def path(bits):
            return literal("true" if b else "false" for b in bits)

        def address(i):
            kind, arm, bits = self.names[i]
            if kind != "node":
                raise ValueError("non-occurrence in a counter")
            return f"({arm},{path(bits)})"

        if name[0] == "carry":
            return ".carry " + literal(address(i) for i in name[1])
        tag, i, j = name
        return f".{tag} {i} {path(j) if tag == 'node' else j}"

    def render(self, ns, w):
        ones = " || ".join(f"i == {j}" for j, b in enumerate(w) if b == "1")
        lines = [
            f"import {ns}",
            f"import {BASE}",
            "import Uniform2754HighSourceOrderedEventOrdEarlySpans",
            "open Uniform2754.EarlyReplay",
            f"namespace {ns}",
            "set_option maxRecDepth 16000",
            "set_option maxHeartbeats 5000000",
            "def coeff (xs : List Nat) (b : Bool) (i j : Scan.State) := xs.getD (9*b.toNat+3*i.val+j.val) 0",
            "def tailCoeff (xs : List Nat) (_ : Bool) (i _j : Scan.State) := xs.getD i.val 0",
            "def labels : List Label := [\n  "
            + ",\n  ".join(self.label(name) for name in self.names)
            + "]",
            "theorem named : Label.agrees labels network = true := by decide +kernel",
            "#print axioms named",
            f"def bits : Skeleton.Bits := fun i => {ones}",
            "theorem addressed : Skeleton.check bits labels = true := by decide +kernel",
            "#print axioms addressed",
            "theorem covered : Skeleton.complete bits labels = true := by decide +kernel",
            "#print axioms covered",
            "def receipt : Receipt where",
        ]
        for key, part in self.parts.items():
            lines.append(f"  {key} := [\n    " + ",\n    ".join(part) + "]")
        lines.extend(
            [
                "theorem localNodes : Skeleton.layout bits labels receipt = true := by decide +kernel",
                "#print axioms localNodes",
                f"def guardSites : List (Nat × Nat) := {literal(self.sites)}",
                "theorem tested : Skeleton.guards scale bits labels guardSites receipt = true := by decide +kernel",
                "#print axioms tested",
                f"def spans : List (List Skeleton.Span) := {literal(self.spans)}",
                "theorem partitioned : Skeleton.partition bits labels spans receipt = true := by decide +kernel",
                "#print axioms partitioned",
                f"def indices : List Nat := {literal(self.order())}",
                "theorem checked : receipt.checks scale network indices = true := by decide +kernel",
                "#print axioms checked",
                f"end {ns}",
                "",
            ]
        )
        return "\n".join(lines)


def generate(q, pattern, dest):
    if len(pattern) != 8 or not set(pattern) <= {"0", "1"} or pattern[4] != "1":
        raise ValueError("expected bits 0,1,7,8,9,10,11,12 with bit 9 set")
    w = pattern[:2] + "00000" + pattern[2:]
    env = envelope(q)
    m = load(w, env)
    receipt = Receipt(run(w, env))
    flag = {
        (t, x): receipt.var(("flag", t, x))
        for t in range(11, 14)
        for x in (i % N for i in range(-4, 6))
        if x != m.R[t] and (t != 11 or x != 0)
    }
    receipt.forest(m, w, flag)
    receipt.direct(m, flag)
    ns = f"Uniform2754EarlyQ{q}Case{pattern}Replay"
    dest.mkdir(parents=True, exist_ok=True)
    path = dest / (ns + "Receipt.lean")
    path.write_text(receipt.render(ns, w))
    return path


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("q", type=int, choices=(1, 29))
    p.add_argument("pattern")
    p.add_argument("out", type=Path)
    args = p.parse_args()
    print(generate(args.q, args.pattern, args.out))
