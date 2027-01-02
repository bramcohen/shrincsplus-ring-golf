"""Factor local expressions in materialized results and check exact let expansion."""
from collections import Counter
from pathlib import Path
import re
import shutil
import string
import sys

block = re.compile(r"^(abbrev [\w.']+\.res : [\w.]+\.Result\s*:=\n)"
                   r"((?: +let e\d+ : E *:= *[^\n]+\n)*)( +⟨⟨[^\n]+⟩)$", re.M)
binding = re.compile(r"^ +let (\w+) : E *:= *(.+)$", re.M)
word = re.compile(r"\b[A-Za-z_]\w*\b")
atom = re.compile(r"\(\.reg \.x\d+\)|\(\.c (?:0x[0-9a-fA-F]+|\d+)#64\)")
stats = Counter()


def subst(expr, values):
    return word.sub(lambda m: values.get(m[0], m[0]), expr)


def expand(definitions, body):
    values = {}
    for name, rhs in definitions:
        values[name] = subst(rhs, values)
    return subst(body, values)


def compact(hit):
    head, lines, body = hit.groups()
    defs = binding.findall(lines)
    stats["sites"] += 1
    used = set(word.findall(lines + body))
    names = iter([c for c in string.ascii_lowercase if c not in used] +
                 [f"v{i}" for i in range(200) if f"v{i}" not in used])
    counts = Counter(word.findall(body))
    for _, rhs in defs:
        counts.update(word.findall(rhs))
    kept, replacements = [], {}
    for name, rhs in defs:
        rhs = subst(rhs, replacements)
        if counts[name] == 1 and rhs.startswith("(") and rhs.endswith(")"):
            replacements[name] = rhs
            stats["inline"] += 1
        else:
            fresh = next(names)
            replacements[name] = fresh
            kept.append((fresh, rhs))
    result = subst(body, replacements)
    indent = body[:len(body)-len(body.lstrip())]
    def line(name, rhs):
        return f"{indent}let {name} : E:={rhs}\n"
    atoms = Counter(atom.findall(result))
    for _, rhs in kept:
        atoms.update(atom.findall(rhs))
    aliases = {}
    for term, count in atoms.most_common():
        if count < 2:
            break
        name = next(names)
        if count * (len(term)-len(name)) > len(line(name, term)):
            aliases[term] = name
    def rewrite(expr):
        return atom.sub(lambda m: aliases.get(m[0], m[0]), expr)
    new = [(v, k) for k, v in aliases.items()] + [(n, rewrite(r)) for n, r in kept]
    result = rewrite(result)
    if expand(defs, body) != expand(new, result):
        raise ValueError(head)
    candidate = head + "".join(line(n, r) for n, r in new) + result
    if len(candidate) >= len(hit[0]):
        return hit[0]
    stats["atoms"] += len(aliases)
    stats["changed"] += 1
    stats["saved"] += len(hit[0].encode()) - len(candidate.encode())
    return candidate


def pilot(src, dst):
    sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
    from build import header_imports
    todo = ["PathMergeCode", "FoldRoundCode", "ChainDigitCode", "PairWriteCode", "Alias29DigestGateCode"]
    dst.mkdir()
    while todo:
        name = todo.pop()
        path = Path(*name.split(".")).with_suffix(".lean")
        if not (src / path).exists() or (dst / path).exists():
            continue
        text = (src / path).read_text()
        todo.extend(header_imports(text))
        (dst / path).parent.mkdir(parents=True, exist_ok=True)
        (dst / path).write_text(block.sub(compact, text))
    print(dict(stats))


def run(src, dst):
    if dst.exists():
        raise FileExistsError(dst)
    shutil.copytree(src, dst)
    for path in sorted(dst.rglob("*.lean")):
        text = path.read_text()
        result = block.sub(compact, text)
        if result != text:
            path.write_text(result)
            stats["files"] += 1
    if not stats["sites"]:
        raise ValueError("no materialized results")
    print(dict(stats))
    print("output", sum(p.stat().st_size for p in dst.rglob("*") if p.is_file()))


if __name__ == "__main__":
    if sys.argv[1] == "--pilot":
        pilot(*map(Path, sys.argv[2:]))
    else:
        run(*map(Path, sys.argv[1:]))
