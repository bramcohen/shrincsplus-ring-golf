"""Rank repeated theorem fragments on an emitted S2 tree."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from decl_shake import parse_module


def fragments(block):
    if block.keyword not in ("lemma", "theorem") or '"' in block.text:
        return
    head = re.search(r"\b(?:theorem|lemma)\s+[^\s(:{\[]+", block.text)
    if not head:
        return
    depth = pending = 0
    for tok in re.finditer(r"\b(?:letI?|haveI?)\b|:=|[(){}\[\]⟨⟩]", block.text[head.end():]):
        if tok[0].startswith(("let", "have")):
            if depth == 0:
                pending += 1
        elif tok[0] == ":=":
            if depth == 0 and pending:
                pending -= 1
                continue
            if depth == 0:
                i = head.end() + tok.start()
                yield "statement", block.text[head.end():i].strip()
                yield "proof", block.text[i+2:].strip()
                return
        else:
            depth += 1 if tok[0] in "({[⟨" else -1
            if depth < 0:
                return


def main(root, original):
    groups = defaultdict(list)
    totals = Counter()
    for path in sorted(root.rglob("*.lean")):
        module = parse_module(path.stem, path.read_text())
        for block in module.blocks:
            for kind, text in fragments(block):
                n = len(text.encode())
                totals[kind] += n
                if n < 32:
                    continue
                pattern = re.sub(r"[0-9]+", "#", text)
                path_ns = ".".join(original.get(x, x) for x in block.ns_prefix.split("."))
                ns = re.sub(r"[0-9]+", "#", path_ns or "root")
                name = (block.names or ["?"])[0]
                key = kind, sha256(pattern.encode()).digest()
                groups[key].append((n, sha256(text.encode()).digest(), ns, path.stem[-4:],
                                    original.get(name, name)))
    print("screened", dict(totals))
    rows = []
    for (kind, fingerprint), items in groups.items():
        if len(items) < 2:
            continue
        size = sum(x[0] for x in items)
        exact = size - sum(dict((x[1], x[0]) for x in items).values())
        namespaces = Counter(x[2] for x in items)
        common = namespaces.most_common(1)[0][0]
        example = next(x for x in items if x[2] == common)
        rows.append((size, exact, len(items), kind, common, len(namespaces),
                     example[3], example[4], fingerprint.hex()[:12]))
    for kind in ("proof", "statement"):
        selected = [r for r in rows if r[3] == kind]
        print(kind, len(selected), sum(r[0] for r in selected), sum(r[1] for r in selected))
    for row in sorted(rows, reverse=True)[:50]:
        print(*row, sep="\t")


if __name__ == "__main__":
    main(Path(sys.argv[1]), json.loads(Path(sys.argv[2]).read_text()))
