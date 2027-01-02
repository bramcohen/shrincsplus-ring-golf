"""Partition R1 by byte changes to comment tokens, names and the residual layout."""
from collections import Counter
from pathlib import Path
import re
import sys

packer, stage = map(Path, sys.argv[1:3])
sys.path.insert(0, str(packer / "generators"))
import Base85PackR3 as r3
import MinSyntaxR1 as r1

files = {}
for path in sorted(stage.rglob("*.lean")):
    mod = ".".join(path.relative_to(stage).with_suffix("").parts)
    src = path.read_text()
    if mod != "Uniform2752CertificateReduced":
        src = r3.pack_hex_literals(src, min_hex_digits=32)[0]
    files[mod] = src
files["Base85Codec2752"] = (packer / "src/Base85Codec2752.lean").read_text()
size = sum(len(src.encode()) for src in files.values())
print("R3", size)
assert size == 64709047
frozen = set("""certificate_reduced Alias29 U2752 Uniform2752Certificate2752
images2752 images2752_signature images2752_bytes images2752_certificate
images2752_certificate_of_inputs images2752_certificate_of_average
installed_completeness sub_completeness decodeNat""".split())
exclude = {"Base85Codec2752"} | {m for m in files if m.startswith("ShrincsGolf")}
mapping = r1.collect_rename_map(files, frozen, exclude)
print("names", len(mapping))
if len(sys.argv) == 4:
    import json
    Path(sys.argv[3]).write_text(json.dumps({v: k for k, v in mapping.items()}, sort_keys=True))
    sys.exit(0)
totals = Counter()
for mod, src in files.items():
    rename = {} if mod == "Base85Codec2752" else mapping
    candidates = set(re.findall(r"\b(?:have|let|intro|obtain)\s+([a-zA-Z_]\w{3,})\b", src))
    for kind, tok in r1.tokenize_lean(src):
        if kind == "comment":
            totals["comments"] += len(tok.encode()) - 1
        if kind == "ident" and tok in rename:
            new = rename[tok]
            key = "namespace" if new[0].isupper() else "leaf"
            totals[key] += len(tok.encode()) - len(new.encode())
        elif kind == "ident" and tok in candidates:
            totals["local_proxy"] += len(tok.encode()) - 2
    out = r1.minify_source(src, rename, tighten_delims=True)
    totals["R1"] += len(out.encode())
    totals["import_lines"] += sum(len(line.encode()) for line in out.splitlines(True)
                                  if line.startswith("import "))
print(dict(totals))
print("layout", size - sum(totals[k] for k in ["comments", "namespace", "leaf", "R1"]))
assert totals["R1"] == 56641935
