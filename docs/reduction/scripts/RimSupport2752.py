"""Size the exact support of the completed-34 certificate in candidate78."""
from hashlib import sha256
import re
import subprocess


def main():
    data = subprocess.check_output([
        "git", "show", "c62a59a2c601966b1edf6add5b43aab7539e0e99:"
        "src/Uniform2754RimArithmeticEndExact78Closed2752.lean"])
    assert len(data) == 1917126
    head, body = data.split(b"def candidate78 : Ledger := [")
    triangle, tail = body.split(b"theorem candidate78Checked")
    expr = rb"\(0x[0-9a-fA-F]+ \* 1070755200000\^[0-9]+\)|0x[0-9a-fA-F]+"
    lines = triangle.splitlines(keepends=True)
    out = []
    count = kept = 0
    for c in range(79):
        for h in range(79-c):
            line = lines[count+1]
            count += 1
            assert (b"[" in line) == (h == 0)
            assert (b"]" in line) == (h == 78-c)
            assert len(re.findall(expr, line)) == 1
            if h <= 2 or (c < 6 and c+h <= 34):
                kept += 1
            else:
                line = re.sub(expr, b"0", line)
            out.append(line)
    assert count == 3160 and kept == 411
    new = b"".join(lines[:1]+out+lines[count+1:])
    saving = len(triangle)-len(new)
    assert len(re.findall(rb"0x", new)) == kept
    print(count, kept, saving, len(data)-saving, saving-640097)
    print(sha256(new).hexdigest())


if __name__ == "__main__":
    main()
