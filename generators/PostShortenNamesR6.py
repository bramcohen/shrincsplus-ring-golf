"""Measure additional post-R2 namespace and theorem-name shortening in a fresh tree."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import shutil
import sys

packer, source, output = map(Path, sys.argv[1:])
sys.path.insert(0, str(packer / 'generators'))
import MinSyntaxR1 as r1

root = re.compile(r'^theorem certificate_reduced\b.*?ShrincsGolf\.Certificate\s+images2752\s+502029\s*:=', re.M | re.S)
namespace = re.compile(r'^namespace\s+([a-zA-Z0-9_.]+)\s*$')
leaf = re.compile(r'^(?:private\s+)?(?:theorem|lemma)\s+([a-zA-Z_][a-zA-Z0-9_]{3,})(?=\s|:)')
words = re.compile(r"[a-zA-Z_][a-zA-Z_0-9']*")
frozen = set(r1.LEAN_KEYWORDS) | set(r1.EXTERNAL_NS) | {"certificate_reduced", "Alias29", "U2752"}
counts = Counter()
namespaces, lemmas = set(), set()
files = sorted(source.rglob("*.lean"))
statements = []
for path in files:
    text = path.read_text()
    statements.extend(root.findall(text))
    if path.name == "Solution.lean":
        frozen.update(words.findall(text))
    for kind, token in r1.tokenize_lean(text):
        if kind == "ident":
            counts[token] += 1
        elif kind == "qident":
            frozen.update(words.findall(token))
    for line in text.splitlines():
        stripped = line.strip()
        ns = namespace.fullmatch(stripped)
        th = leaf.match(stripped)
        if ns:
            namespaces.update(s for s in ns[1].split(".") if len(s) >= 4 and s[0].isupper())
        elif th:
            lemmas.add(th[1])
        elif stripped.startswith(("import ", "#", "attribute ", "open scoped ")) or r1.SYNTAX_RE.match(stripped):
            frozen.update(words.findall(stripped))
        else:
            match = re.match(r'^(?:(?:private|protected|noncomputable)\s+)*(?:def|inductive|structure|abbrev|class|instance)\s+([\w.]+)', stripped)
            if match:
                frozen.update(match[1].split("."))
assert len(statements) == 1
frozen.update(words.findall(statements[0]))
used = set(counts) | frozen
mapping = {}
by_kind = {}
for label, pool, gen in [("namespace", namespaces, r1.short_ns_gen),
                         ("theorem", lemmas - namespaces, r1.short_name_gen)]:
    names = gen(used)
    delta = number = 0
    for old in sorted(pool - frozen, key=lambda s: (-counts[s], s)):
        if counts[old] < 2:
            continue
        new = next(names)
        assert len(new) < len(old)
        mapping[old] = new
        delta += counts[old] * (len(old) - len(new))
        number += 1
    by_kind[label] = delta
    print(label, number, delta, flush=True)

assert len(set(mapping.values())) == len(mapping)
assert not set(mapping.values()).intersection(counts)
shutil.copytree(source, output)
after = []
for path in files:
    text = path.read_text()
    result = "".join(mapping.get(t, t) if k == "ident" else t for k, t in r1.tokenize_lean(text))
    after.extend(root.findall(result))
    (output / path.relative_to(source)).write_text(result)
assert statements == after
assert (source / "Solution.lean").read_bytes() == (output / "Solution.lean").read_bytes()
print("root", len(after[0].encode()), sha256(after[0].encode()).hexdigest())
sizes = [sum(p.stat().st_size for p in d.rglob("*") if p.is_file()) for d in (source, output)]
assert sizes[0] - sizes[1] == sum(by_kind.values())
print("bytes", *sizes, sizes[0] - sizes[1])
