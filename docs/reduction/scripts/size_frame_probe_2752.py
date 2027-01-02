"""Generate a scratch module comparing all re-encoded fields with the source literals."""
from pathlib import Path
import re
import sys

original, changed = map(Path, sys.argv[1:])
number = rb"\b0x[0-9a-fA-F]{32,}\b"
replacement = rb'\(eval% \(Alias29.Streams.decodeShort "[^"]+" \[\d+\]\).headD 0\)'
print("import ImageStreamCodec2752")
count = 0
for path in sorted(original.glob("LateDirectFrames*.lean")):
    before = re.findall(number, path.read_bytes())
    after = re.findall(number + b"|" + replacement, (changed / path.name).read_bytes())
    for old, new in zip(before, after, strict=True):
        if old == new:
            continue
        if not re.fullmatch(replacement, new):
            raise ValueError(path)
        count += 1
        print(f"theorem fieldEq{count} : {new.decode()} = {old.decode()} := rfl")
if count == 0:
    raise ValueError("no changes")
print(f"#print axioms fieldEq{count}")
