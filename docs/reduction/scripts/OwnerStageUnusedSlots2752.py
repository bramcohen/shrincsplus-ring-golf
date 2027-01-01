"""Check unvisited quarter-tip coordinates on an installed successful trace."""

from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory


def observe():
    fixture = runpy.run_path(str(Path(__file__).with_name("SignLogFixedCover2752.py")))
    source = fixture["runner"]()
    hook = "      if (logging)"
    assert source.count(hook) == 1
    source = source.replace(hook, r"""
      if (pc == 0x70a4 || pc == 0x7110)
        cerr << "Q " << pc << " " << hexbytes(&mem[src], 16) << '\n';
""" + hook)
    with TemporaryDirectory() as directory:
        path = Path(directory)
        for name, module, width, digest in [
            ("code", "SignLogCode2752", 32,
             "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"),
            ("data", "SignImage2752", 8,
             "e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b"),
        ]:
            blob = fixture["blocks"](module, width)
            assert sha256(blob).hexdigest() == digest
            (path / name).write_bytes(blob)
        (path / "runner.cpp").write_text(source)
        libs = [] if sys.platform == "darwin" else ["-lcrypto"]
        subprocess.run(["c++", "-O3", "-std=c++17", "runner.cpp", "-o", "runner", *libs],
                       cwd=path, check=True)
        result = subprocess.run(["./runner", "sign", "code", "data"],
                                cwd=path, env=dict(os.environ, CONTROL="1"),
                                check=True, capture_output=True, text=True)
    return json.loads(result.stdout), result.stderr.splitlines()


def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    result, events = observe()
    assert result["reason"] == "success" and result["pc"] == 0x74BC
    assert (result["steps"], result["cycles"]) == (547853695, 1104091702)
    payments = [line.split() for line in events if line.startswith(f"{0x13c0} ")]
    assert len(payments) == 1 and payments[0][1:3] == ["57662", "410"]

    site = 11
    counts = Counter()
    nonces = []
    headers = set()
    for line in events:
        if not line.startswith("Q "):
            continue
        _, pc, raw = line.split()
        block = bytes.fromhex(raw)
        header = int.from_bytes(block[:8], "little")
        serial = int.from_bytes(block[8:], "little")
        row = (serial >> 26) & 63
        if row != 1 or (serial >> 14) & 255 != site:
            continue
        assert header % 256 == 231
        headers.add(header)
        degree = ((serial >> 8) & 15) - 1
        assert int(pc) == (0x70A4 if degree == 7 else 0x7110)
        counts[degree] += 1
        if degree == 7:
            nonces.append(serial >> 32)
    assert len(headers) == 1
    assert counts == Counter({degree: 3 for degree in range(8)})
    assert sorted(nonces) == [0, 1, 2]
    print(f"success {result['steps']} {result['cycles']}; site {site} starts 0 1 2; three calls at each degree")
    print("unused quarter ordinals 3 4")


if __name__ == "__main__":
    main()
