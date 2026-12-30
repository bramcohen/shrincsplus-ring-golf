"""Compare failure-log signer packets with normalized stage packets on the public fixture.

Run from the repository root. Uses only the submitted signer literals, the
default public input and a temporary copy of tools/rv-run.cpp. Force the
four retry handlers on visits 1 to 4 in both copies of each stage. Never
use this instrumented run to measure cost.
"""

import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[3]

# Mode 0 records the live run. Mode 1 queries the zero-leaf representative.
# Mode 2 replays with the selected leaf and checks the target at the exit.
STAGES = r"""
  struct State {
    Word regs[32];
    Bytes mem;
    Word pc;
  };
  State templ, actual, reached;
  auto store = [&](State &t) {
    copy(r, r + 32, t.regs);
    t.mem = mem;
    t.pc = pc;
  };
  auto reset = [&](const State &t) {
    copy(t.regs, t.regs + 32, r);
    mem = t.mem;
    pc = t.pc;
  };
  auto get = [&](Word a) { return le(mem.data() + a, 8); };
  auto put = [&](Word a, Word v) {
    for (int i = 0; i < 8; ++i)
      mem[a + i] = v >> (8 * i);
  };
  int active = -1, mode = 0, count = 0;
  Word srcTarget = 0, ix = 0;
  Word ends[] = {0x1d68, 0x1f0c, 0x2054, 0}, miss[] = {0x142c, 0x143c, 0x8cd8, 0x8ce8};
  Word start[] = {0x13c0, 0x1e00, 0x1f64, 0x20ac};
  Word atCursor = 0;
  Bytes transcript;
  Word tally[4][6] = {};
  map<Word, Word> sites;
  bool inDecode = false;
  vector<Word> expectedLog;
  Word startupQueries = 0;
  auto restart = [&]() {
    Word u = actual.regs[12], c = actual.regs[13], b = actual.regs[16],
         a = le(actual.mem.data() + 4160, 8) & 511;
    reset(templ);
    if (active < 3) {
      if (active == 0 && mode == 1)
        c = 0;
      if (active < 1 || (active == 1 && mode == 1))
        b = 0;
      if (active < 2 || (active == 2 && mode == 1))
        a = 0;
      put(4104, 0);
      put(4112, 0);
      put(4160, a);
      put(4168, 0);
      put(4176, 0);
      put(4184, 0);
    } else {
      for (auto x : {4104, 4112, 4160, 4168, 4176, 4184})
        put(x, le(actual.mem.data() + x, 8));
    }
    r[2] = 0x18d0;
    r[10] = 1;
    r[11] = active == 3 ? actual.regs[11] : 0;
    r[12] = u;
    r[13] = c;
    r[16] = b;
    r[18] = 0x58000 + u;
    r[19] = 0x59000 + 64 * u + c / 8;
    r[20] = 1ULL << (c % 8);
    r[25]++;
    pc = 0x13c0;
    inDecode = true;
    ix = 0;
  };
  while (steps < limit) {
    if (pc == 0x1450 && mode == 0) {
      if (get(0x58200) != expectedLog.size())
        throw runtime_error("log length mismatch");
      for (Word i = 0; i < expectedLog.size(); ++i)
        if (get(0x58208 + i * 8) != expectedLog[i])
          throw runtime_error("log entry mismatch");
      cerr << "log entries " << expectedLog.size() << "\n";
    }
    if (pc == 0x1238 && templ.mem.empty())
      store(templ);
    if (active < 0 && pc == 0x13c0) {
      store(actual);
      active = 0;
      count++;
      transcript.clear();
    }
    if (inDecode && pc == 0x1b48) {
      inDecode = false;
      if (active > 0) {
        put(0x18f0, srcTarget);
        put(0x18f8, 0);
        Word index;
        index = (actual.regs[12] < 312 ? 7 : 6) + 8 +
                (active >= 2 ? (actual.regs[16] < 960 ? 9 : 8) : 0) + (active >= 3 ? 8 : 0);
        if (atCursor != 0x710e0 - 24 * index)
          throw runtime_error("cursor disagrees");
        put(0x1908, atCursor);
        pc = start[active];
      }
    }
    if (active < 0 && mode == 0 && pc == 0x1e00)
      active = 1;
    if (active < 0 && mode == 0 && pc == 0x1f64)
      active = 2;
    if (active < 0 && mode == 0 && pc == 0x20ac)
      active = 3;
    if (active > 0 && mode == 0 && pc == start[active]) {
      srcTarget = get(0x18f0);
      atCursor = get(0x1908);
      transcript.clear();
    }
    // Exercise the four retry handlers on the public fixture.
    if (active >= 0 && active + 1 == count) {
      if ((active == 0 && pc == 0x1c88) || (active == 1 && pc == 0x1e10) ||
          (active == 2 && pc == 0x1f74))
        r[10] = 0;
      if (active == 3 && pc == 0x74bc)
        pc = 0x8ce8;
    }
    if (active >= 0 && !inDecode &&
        (pc == ends[active] || pc == miss[active] || pc == 0x136c ||
         (active == 3 && pc >= 4096 && pc < 4096 + raw.size() &&
          code[(pc - 4096) / 4] == 0x73 && r[5] == 1))) {
      if (mode == 0) {
        if (pc == 0x8cd8 || pc == 0x8ce8) {
          Word packed = (le(actual.mem.data() + 4160, 8) & 511) + (actual.regs[16] << 9) +
                        (actual.regs[13] << 19) + (actual.regs[12] << 28);
          expectedLog.push_back(pc == 0x8cd8 ? 2 * (packed >> 9) : 2 * packed + 1);
        }
        store(reached);
        mode = active == 3 ? 2 : 1;
        restart();
        continue;
      }
      if (ix != transcript.size() || pc != reached.pc)
        throw runtime_error("trace length or exit mismatch");
      if (mode == 1) {
        mode = 2;
        restart();
        continue;
      }
      if (active < 3 && pc == ends[active] &&
          get(0x18f0) != le(reached.mem.data() + 0x18f0, 8))
        throw runtime_error("target differs");
      if (active == 3 && r[10] != reached.regs[10] && pc != 0x8ce8)
        throw runtime_error("owner exit differs");
      cerr << "visit " << count << " stage " << 3 - active << " matched " << ix / 64
           << " packets at " << hex << pc << dec << "\n";
      reset(reached);
      active = -1;
      mode = 0;
    }
  """

# A conservative row test suffices here. Check the position even on tag
# 231 calls with row below 2 whose degree would leave them unclassified.
PACKET = r"""
  if (templ.mem.empty()) {
    Word w = get(src), tag = w % 256, kind = w / 256 % 16, layer = w / 4096 % 16;
    if (n != 64 || w == 3 || tag == 4 || tag == 231 ||
        (tag == 0 && (kind == 5 || kind == 6 ||
          ((kind == 1 || kind == 2 || kind == 9) && layer < 3))))
      throw runtime_error("startup query outside the common set");
    ++startupQueries;
  }
  if (active >= 0) {
    if (n != 64)
      throw runtime_error("multi-block");
    if (mode == 0) {
      Word w0 = get(src), w1 = get(src + 8), tag = w0 % 256, kind = w0 / 256 % 16,
           layer = w0 / 4096 % 16;
      Word packed = (le(actual.mem.data() + 4160, 8) & 511) + (actual.regs[16] << 9) +
                    (actual.regs[13] << 19) + (actual.regs[12] << 28);
      Word row = ~Word(0), j = 4;
      if (w0 == 3) {
        j = 5;
        if (!equal(mem.data() + src, mem.data() + src + 64, actual.mem.data() + 0x1000))
          throw runtime_error("different message");
      } else if (tag == 0 && (kind == 1 || kind == 2 || kind == 9) && layer < 3) {
        j = layer + 1;
        row = w1;
      } else if (tag == 4 && kind < 4) {
        j = kind;
        row = (w0 >> 12) + (kind == 1 ? 1024 : 512) * w1;
        if (kind == 0)
          row = (w0 >> 12) % 512 + 512 * w1;
      } else if (tag == 231 && ((w1 >> 26) & 63) < 2) {
        j = 0;
        row = w0 >> 8;
      } else if (tag == 0 && (kind == 5 || kind == 6)) {
        j = 0;
        row = kind == 6 ? w1 : w1 % (1ULL << 48);
      }
      Word shift[4] = {0, 9, 19, 28};
      if (j < 4 && (row != (packed >> shift[j]) || j != 3 - active)) {
        cerr << "wrong row at " << hex << pc << " " << w0 << " " << w1 << " row " << row
             << " stage " << active << " expected " << (packed >> shift[j]) << dec << "\n";
        throw runtime_error("row address mismatch");
      }
      tally[active][j]++;
      sites[(pc << 16) | (j << 12) | (tag == 0 ? kind << 8 : 0) | tag]++;
    }
    if (mode == 0)
      transcript.insert(transcript.end(), mem.data() + src, mem.data() + src + n);
    else {
      if (ix + n > transcript.size() ||
          !equal(mem.data() + src, mem.data() + src + n, transcript.data() + ix)) {
        cerr << "mismatch " << active << " mode " << mode << " pc " << hex << pc << dec
             << " query " << ix / 64 << "\n";
        throw runtime_error("different query");
      }
      ix += n;
    }
  }
"""

COUNTS = r"""
  cerr << "common startup " << startupQueries << "\n";
  for (auto t : sites)
    cerr << hex << (t.first >> 16) << " " << (t.first & 65535) << " " << dec << t.second
         << "\n";
  for (int i = 0; i < 4; i++) {
    cerr << "stage " << 3 - i;
    for (auto a : tally[i])
      cerr << " " << a;
    cerr << "\n";
  }
"""


def image_part(source, start, stop, width, size):
    text = source.split("def " + start + " :", 1)[1].split("def " + stop, 1)[0]
    values = bytearray()
    for count, body in re.findall(rf"blocks {width} (\d+) \[([^\]]*)\]", text):
        for literal in re.findall(r"0x[0-9a-fA-F]+", body):
            values.extend(int(literal, 16).to_bytes(width * int(count) // 8, "little"))
    assert len(values) == size
    return values


def instrument():
    runner = "#include <map>\n" + (ROOT / "tools/rv-run.cpp").read_text()
    for anchor, replacement in [
        ("  while (steps < limit) {", STAGES),
        ("      Byte answer[32];", PACKET + "      Byte answer[32];"),
        ("  bool success =", COUNTS + "  bool success ="),
    ]:
        assert runner.count(anchor) == 1
        runner = runner.replace(anchor, replacement)
    return runner


def check(directory):
    source = (ROOT / "src/SignImage2752.lean").read_text()
    log = (ROOT / "src/SignLogImage2752.lean").read_text()
    (directory / "code").write_bytes(image_part(log, "code", "image", 32, 32024))
    (directory / "data").write_bytes(image_part(source, "payload", "image", 8, 40960))
    (directory / "fixture.cpp").write_text(instrument())
    command = ["c++", "-O3", "-std=c++17", "fixture.cpp", "-o", "fixture"]
    if sys.platform.startswith("linux"):
        command.append("-lcrypto")
    subprocess.run(command, cwd=directory, check=True)
    run = subprocess.run(["./fixture", "sign", "code", "data"], cwd=directory,
                         text=True, capture_output=True)
    print(run.stderr, end="")
    run.check_returncode()
    assert json.loads(run.stdout)["reason"] == "success"
    matches = re.findall(r"visit (\d+) stage (\d+) matched (\d+) packets at ([0-9a-f]+)", run.stderr)
    assert re.findall(r"log entries (\d+)", run.stderr) == ["0", "0", "1", "2"]
    assert "common startup 395521" in run.stderr
    expected = ["142c", "1d68", "143c", "1d68", "1f0c", "8cd8",
                "1d68", "1f0c", "2054", "8ce8", "1d68", "1f0c", "2054", "74bc"]
    assert [exit_pc for _, _, _, exit_pc in matches] == expected
    assert sum(int(n) for _, _, n, _ in matches) == 11463641
    assert all(line.endswith(" 0") for line in run.stderr.splitlines() if line.startswith("stage "))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        check(Path(tmp))
