"""Exercise the fourteenth-refusal branch on the default public signer fixture.

The temporary runner changes HASH replies only. All branch decisions, memory,
registers and instructions come from the submitted signer. Stop both runs as soon as the next layer starts.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from SignLogTargetFixture2752 import image_part


TRACE = r"""
  int offered = 0;
  while (steps < limit) {
    if (pc == 0x13c0)
      cerr << "paid nonce " << r[25] - 1 << " d " << r[12] << "\n";
    if (pc == 0x1c88 || pc == 0x136c || pc == 0x1374 || pc == 0x142c || pc == 0x1450 || pc == 0x1e00)
      cerr << hex << pc << dec << " x10 " << r[10] << " refused "
           << le(mem.data() + 0x18f8, 8) << " offers " << offered << "\n";
    if (pc == 0x1e00) {
      reason = "breakpoint";
      break;
    }
"""

REPLIES = r"""
      if (n == 64) {
        Word header = le(mem.data() + src, 8);
        Word salt = le(mem.data() + src + 8, 8);
        auto put = [&](int limb, Word x) {
          for (int j = 0; j < 8; ++j)
            answer[8 * limb + j] = x >> (8 * j);
        };
        if (header == 3 && le(mem.data() + src + 16, 8) == 0xb7caa39 &&
            (salt == 0x28c103852021b2b0 || salt == 0x28c103852021b2b1)) {
          Word i = salt & 1;
          cerr << "message " << i << "\n";
          constexpr Word mark = 72286;
          put(0, 0);
          put(1, ((mark / 33546) * 87300939375ULL + i * 351) << 14);
          put(2, 0);
          put(3, (mark % 33546) * 274941996890625ULL << 1);
          if (CONTROL && !i)
            fill(answer, answer + 32, 255);
        }
        if ((header == 0x304 || header == 0x1304) && salt == 0) {
          const Word *reply = header == 0x304 ? ZERO_RANK : MIDDLE_RANK;
          for (int i = 0; i < 4; ++i)
            put(i, reply[i]);
          ++offered;
        }
      }
"""


def words(name, value):
    parts = [(value >> (64*i)) % 2**64 for i in range(4)]
    return f"constexpr Word {name}[] = {{" + ", ".join(f"{x}ULL" for x in parts) + "};\n"


def check(directory):
    source = (ROOT / "src/SignImage2752.lean").read_text()
    log = (ROOT / "src/SignLogImage2752.lean").read_text()
    (directory / "code").write_bytes(image_part(log, "code", "image", 32, 32024))
    (directory / "data").write_bytes(image_part(source, "payload", "image", 8, 40960))
    runner = (ROOT / "tools/rv-run.cpp").read_text()
    nx = 3148529139868753445447607718517575
    constants = words("ZERO_RANK", nx * 49781) + words("MIDDLE_RANK", nx * 8912 + nx // 2)
    for anchor, replacement in [
        ("  while (steps < limit) {", constants + TRACE),
        ("      if (logging)", REPLIES + "      if (logging)"),
    ]:
        assert runner.count(anchor) == 1
        runner = runner.replace(anchor, replacement)
    (directory / "fixture.cpp").write_text(runner)
    for control in (0, 1):
        command = ["c++", "-std=c++17", "-O3", f"-DCONTROL={control}", "fixture.cpp", "-o", "fixture"]
        if sys.platform.startswith("linux"):
            command.append("-lcrypto")
        subprocess.run(command, cwd=directory, check=True)
        result = subprocess.run(["./fixture", "sign", "code", "data"], cwd=directory,
                                text=True, capture_output=True)
        print(result.stderr, end="")
        trace = result.stderr.splitlines()
        out = json.loads(result.stdout)
        before = ["message 0"]
        if not control:
            before += ["paid nonce 0 d 0", "1c88 x10 0 refused 14 offers 14",
                       "142c x10 0 refused 14 offers 14", "1450 x10 0 refused 14 offers 14"]
        before += ["message 1", "paid nonce 1 d 1", f"1c88 x10 1 refused 0 offers {1 if control else 15}"]
        assert trace[:-1] == before and trace[-1].startswith("1e00 ")
        assert out["reason"] == "breakpoint" and out["pc"] == 0x1e00


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        check(Path(tmp))
