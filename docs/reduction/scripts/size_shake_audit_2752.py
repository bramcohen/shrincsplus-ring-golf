"""Compare the R4 stage with the source checkout, using the packer's token model."""
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
import decl_shake as shake

private = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|unsafe|partial)\s+)*private\b")


def names(block):
    yield from block.names
    for name in block.full_names:
        parts = name.split(".")
        for i in range(len(parts)):
            yield ".".join(parts[i:])


def reach(graph, bits):
    masks = {}
    for mod in TopologicalSorter(graph).static_order():
        mask = bits.get(mod, 0)
        for dep in graph.get(mod, []):
            mask |= masks[dep]
        masks[mod] = mask
    return masks


def audit(src, stage):
    before, after, users = {}, {}, {}
    counts = Counter()
    dropped = defaultdict(int)
    hashes = set()
    missing = set()
    todo = ["Uniform2752CertificateReduced", "Images2752"]
    while todo:
        mod = todo.pop()
        if mod in before or mod.split(".")[0] in shake.EXTERNAL_ROOTS:
            continue
        path = Path(*mod.split(".")).with_suffix(".lean")
        if not (src / path).exists():
            missing.add(mod)
            continue
        bit = 1 << len(before)
        raw = (src / path).read_bytes()
        counts["raw"] += len(raw)
        pm = shake.parse_module(mod, raw.decode())
        before[mod] = pm.imports
        todo.extend(pm.imports)
        text = ""
        if (stage / path).is_file():
            data = (stage / path).read_bytes()
            digest = sha256(data).digest()
            counts["duplicate_bytes"] += len(data) if digest in hashes else 0
            hashes.add(digest)
            counts["stage"] += len(data)
            text = data.decode()
            after[mod] = re.findall(r"^import (\S+)", text, re.M)
        tokens, local, retained = set(), set(), set()
        declarations = [b for b in pm.blocks if b.kind in ("decl", "effect")]
        for b in pm.blocks:
            if b.kind == "diag" and b.text not in text:
                counts["diag_" + b.keyword] += len(b.text.encode())
        removed = []
        for block in declarations:
            if block.text in text:
                counts["kept"] += 1
                tokens.update(block.tokens)
                retained.update(block.names)
            else:
                removed.append(block)
                counts["removed"] += 1
                if private.match(block.stripped.lstrip()) and not block.is_effect:
                    local.update(names(block))
                else:
                    for key in names(block):
                        dropped[key] |= bit
        counts["private_losses"] += len(local & tokens)
        if text:
            if len(declarations) - len(removed) == 1:
                counts["single_files"] += 1
                counts["single_already_pruned"] += sum(len(b.text.encode()) for b in removed)
            users[mod] = tokens
        for block in removed:
            overlap = block.tokens & retained
            if overlap and counts["reverse_examples"] < 4:
                print("removed user candidate", mod, block.names, sorted(overlap)[:3])
                counts["reverse_examples"] += 1
    bits = {m: 1 << i for i, m in enumerate(before)}
    live = sum(bits[m] for m in after)
    old, new = reach(before, bits), reach(after, bits)
    for mod, tokens in users.items():
        counts["lost_import_pairs"] += (old[mod] & live & ~new[mod]).bit_count()
        counts["public_losses"] += sum((old[mod] & dropped.get(t, 0)).bit_count() for t in tokens)
    print(len(before), len(after), sorted(missing))
    print(dict(counts))


if __name__ == "__main__":
    audit(Path(sys.argv[1]), Path(sys.argv[2]))
