"""Replay the fixed-cover witness with the repository public RV64 runner."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
# First fifteen message replies in byte order, keyed by observed HT2 row.
ROWS = {
    83: "92471d0e4277785ad754dc51863347b24028aff306888ead1da1ca231fc902a6",
    369: "ee286c6a32959850947dc6dfd14a486121062378399fda2c3ec292d1e44487a2",
    108: "6f64026dc5518638fc7359af5fe0bcfd358325f37eb51caba86c7292667d1dec",
    61: "d10242aae6c3fb7c8925e231b8d83a004f0bc91d47f92696a2a31c8132b51a2f",
    265: "90f64f46b162f15786fb3b7562c9d830c41277e4ed875066edbf717dd8cd8981",
    300: "b18b15d454b92094a1c67ace2c60017b6b7e961a4ddb7d941ca23055a9e18751",
    199: "0f711a83f5c2781a96de1d932c5546746bc03c62aa0d5ecb5fead620162daa8f",
    311: "676ca57b03b23b1492e52d74d17aed8bad8a665ed7c5740be2db5b63eb0ed192",
    45: "6354ededa9ec30835799364e0fc3a72df8f0f790884ff02d701871e4d2601513",
    359: "5154de461fe398a6380315785ba2ae039a3195c499e82ef03fcf06183259c028",
    143: "c15df3b6702084fa427deaee3ecf38ee17e35aa176e8407d9a0d115ae27687e6",
    81: "dbddaa9411bcba6b85f022d1923c76d1391636328dc204dc6f49cf20b11ea5b8",
    67: "1c7a796e0e682c5089c65c0c6d7986b38286c90a22d6b1c75d71a58ace4742da",
    37: "bee7dc13b000082cecfb40727bd16842f5e34d90ec104cb38a544d82a6e4f832",
    315: "4b72c535fb9208e4b7eb29e73e52f0e6f78c3bf3fa9afb85993687b9d7fc5f20",
}


def blocks(module, width):
    text = (ROOT / "src" / (module + ".lean")).read_text()
    return b"".join(int(x, 16).to_bytes(width * int(n) // 8, "little")
                    for n, body in re.findall(r"blocks %d (\d+) \[([^\]]+)\]" % width, text)
                    for x in re.findall(r"0x[0-9a-fA-F]+", body))


def runner():
    source = (ROOT / "tools/rv-run.cpp").read_text()
    # Observe entry, scan, gate, payment, failure and retry boundaries.
    trace = r"""
    if (pc == 0x1010 || pc == 0x1238 || pc == 0x1378 || pc == 0x13c0 ||
        pc == 0x142c || pc == 0x143c || pc == 0x8cd8 || pc == 0x8ce8 ||
        pc == 0x1454 || pc == 0x11d8 || pc == 0x136c || pc == 0x1374)
      cerr << pc << " " << r[25] << " " << r[12] << " " << r[10] << " "
           << r[6] << " " << hexbytes(&mem[4104],16) << " "
           << le(&mem[4992],8) << " " << le(&mem[5000],8) << '\n';
"""
    oracle = """
      static const Word rows[] = {%s};
      static const Byte replies[15][32] = {%s};
      const Byte *q = &mem[src];
      if (n == 64 && q[0] == 0 && (q[1] >> 4) == 2 &&
          find(rows,rows+15,le(q+8,8)) != rows+15)
        fill_n(answer,32,0);
      if (n == 64 && le(q,8) == 3 && !control) {
        Word i = le(q+8,8) - 0x28c103852021b2b0ULL;
        if (i < 15) copy_n(replies[i],32,answer);
      }
""" % (",".join(map(str, ROWS)), ",".join(
        "{" + ",".join(map(str, bytes.fromhex(v))) + "}" for v in ROWS.values()))
    loop = "  while (steps < limit) {"
    log = "      if (logging)"
    assert source.count(loop) == source.count(log) == 1
    return source.replace(loop, "  const bool control = getenv(\"CONTROL\");\n" +
                          loop + trace).replace(log, oracle + log)


def run(path, control):
    import os
    env = dict(os.environ)
    env.pop("CONTROL", None)
    if control:
        env["CONTROL"] = "1"
    proc = subprocess.run(["./runner", "sign", "code", "data"], cwd=path,
                          check=True, env=env, text=True, capture_output=True)
    result = json.loads(proc.stdout)
    events = [line.split() for line in proc.stderr.splitlines()]

    def at(pc, field):
        return [int(e[field]) for e in events if int(e[0]) == pc]

    assert len(at(0x1010, 3)) == 1 and at(0x1010, 3)[0] != 0
    scans = [e for e in events if int(e[0]) == 0x1238]
    assert at(0x1238, 1) == list(range(57662 if control else 15))
    assert at(0x1378, 1) == ([57661] if control else list(range(15)))
    assert at(0x13c0, 2) == ([410] if control else list(ROWS))
    assert at(0x13c0, 1) == ([57662] if control else list(range(1, 16)))
    assert not any(at(pc, 1) for pc in (0x143c, 0x8cd8, 0x8ce8))
    if control:
        assert result["reason"] == "success" and result["pc"] == 0x74bc
        assert not at(0x142c, 1)
    else:
        assert result["reason"] == "halt-nonzero" and result["pc"] == 0x1374
        assert at(0x1454, 4) == list(range(1, 16))
        assert [int(e[0]) for e in events[1:]] == [
            0x11d8, 0x1238, 0x1378, 0x13c0, 0x142c, 0x1454
        ] * 15 + [0x136c, 0x1374]
    print(result["reason"], result["steps"], result["cycles"], scans[0][6], scans[0][7])
    return scans[0][6:]


def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        for name, module, width, digest in [
            ("code", "SignLogCode2752", 32, "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"),
            ("data", "SignImage2752", 8, "e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b"),
        ]:
            data = blocks(module, width)
            assert sha256(data).hexdigest() == digest
            (path / name).write_bytes(data)
        (path / "runner.cpp").write_text(runner())
        libs = [] if sys.platform == "darwin" else ["-lcrypto"]
        subprocess.run(["c++", "-O3", "-std=c++17", "runner.cpp", "-o", "runner", *libs],
                       cwd=path, check=True)
        assert run(path, False) == run(path, True)


if __name__ == "__main__":
    main()
