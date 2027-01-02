"""Generate a scratch Lean comparison of the two decoded byte streams."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_families_2752 import inflate

original, changed = map(Path, sys.argv[1:])
print("import ImageStreamCodec2752")
count = 0
for pattern in ("Uniform2752S1bLoad*Data.lean", "Uniform2752InteriorBandSieveBinsData*.lean"):
    for path in sorted(original.glob(pattern)):
        old = path.read_bytes()
        new = (changed / path.name).read_bytes()
        decoder = "decodeShort" if b"Alias29.Streams.decodeShort " in new else "decode"
        streams = rb'private def \w+ : String := "([^"\n]+)"'
        for a, b in zip(re.findall(streams, old), re.findall(streams, new), strict=True):
            if a == b and decoder == "decode":
                continue
            count += 1
            n = len(inflate(a))
            print(f'#eval show IO Unit from do\n  let lens := List.replicate {n} 1')
            print(f'  let a := Alias29.Streams.decode "{a.decode()}" lens')
            print(f'  let b := Alias29.Streams.{decoder} "{b.decode()}" lens')
            print(f'  unless a.length == {n} && a == b do')
            print(f'    throw (IO.userError "stream {count}")')
if count == 0:
    raise ValueError("no streams")
