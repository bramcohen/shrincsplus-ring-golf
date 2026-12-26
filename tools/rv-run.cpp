// Standalone, deterministic test runner for the public ShrincsGolf RV64IM image ABI.
// The reference is ShrincsGolf/{Riscv,Programs,Parameters}.lean and the pinned riscv-zkvm.
// HASH uses SHA-256 of the query bytes, optionally prefixed by a public 32-byte seed.
// Intended for public fixtures only. Dumps and traces may include the secret
// seed and intermediate values. This runner is outside the Lean certificate.
// Guest failures are JSON results. Use "reason" to check the guest exit.
// Build with c++ -O3 -std=c++17 tools/rv-run.cpp -o rv-run (add -lcrypto on Linux).

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
#else
#include <openssl/sha.h>
#endif

using namespace std;

using Word = uint64_t;
using Encoding = uint32_t;
using Byte = uint8_t;
using Bytes = vector<Byte>;
constexpr Word memSize = 1ULL << 24, maxImage = 1ULL << 20, maxSteps = 1ULL << 36, entry = 4096;

static Word number(const string &x, int base = 0) {
  if (x.empty() || x.find_first_of("+- \r\t\n\f\v") != string::npos)
    throw runtime_error("invalid number");
  size_t n = 0;
  Word v = stoull(x, &n, base);
  if (n != x.size())
    throw runtime_error("invalid integer " + x);
  return v;
}

static Bytes load(const string &p) {
  ifstream stream(p, ios::binary | ios::ate);
  if (!stream || stream.tellg() < 0 || Word(stream.tellg()) > memSize)
    throw runtime_error("cannot read " + p);
  Bytes v(size_t(stream.tellg()));
  stream.seekg(0);
  if (!v.empty() && !stream.read(reinterpret_cast<char *>(v.data()), v.size()))
    throw runtime_error(p);
  return v;
}

static void save(const string &p, const Byte *v, Word n) {
  ofstream stream(p, ios::binary);
  if (!stream.write(reinterpret_cast<const char *>(v), n).flush())
    throw runtime_error("cannot write " + p);
}

static string hexbytes(const Byte *v, Word n) {
  string s;
  s.reserve(2 * n);
  const char *a = "0123456789abcdef";
  for (Word i = 0; i < n; i++) {
    s += a[v[i] >> 4];
    s += a[v[i] & 15];
  }
  return s;
}

static void sha(const Byte *bytes, Word n, Byte *dest) {
#ifdef __APPLE__
  CC_SHA256(bytes, CC_LONG(n), dest);
#else
  SHA256(bytes, n, dest);
#endif
}

static Bytes input(const string &s, Word n, int start = -1) {
  Bytes v;
  if (s.empty()) {
    v.resize(n);
    if (start >= 0)
      for (Word i = 0; i < n; i++)
        v[i] = Byte(start + i);
  } else if (s[0] == '@')
    v = load(s.substr(1));
  else if (s.size() == 2 * n) {
    for (Word i = 0; i < n; i++)
      v.push_back(number(s.substr(2 * i, 2), 16));
  }
  if (v.size() != n)
    throw runtime_error("wrong input size, expected " + to_string(n) + " bytes");
  return v;
}

static Word sx(Word x, int n) {
  Word sign = 1ULL << (n - 1);
  return ((x & ((sign - 1) | sign)) ^ sign) - sign;
}

static Word le(const Byte *p, int n) {
  Word x = 0;
  for (int i = n - 1; i >= 0; i--)
    x = (x << 8) | p[i];
  return x;
}

static Word divop(Word a, Word b, unsigned funct3) {
  if (!b)
    return funct3 < 6 ? ~Word(0) : a;
  if (funct3 == 5)
    return a / b;
  if (funct3 == 7)
    return a % b;
  if (a == 1ULL << 63 && b == ~Word(0))
    return funct3 == 4 ? a : 0;
  return funct3 == 4 ? Word(int64_t(a) / int64_t(b)) : Word(int64_t(a) % int64_t(b));
}

static void openlog(ofstream &s, const string &p) {
  s.open(p);
  if (!s)
    throw runtime_error("cannot write " + p);
}

int main(int argc, char **argv) try {
  if (argc < 4)
    throw runtime_error(
        "usage: rv-run keygen|sign|verify code.bin data.bin "
        "[--secret/--message/--pk/--signature hex or @path] [--steps N] [--stop pc] "
        "[--sig-size bytes] [--regs] [--out path] [--dump path] [--profile path] "
        "[--oracle-seed 64-hex-digits] [--hash-log path] [--trace path]");
  string kind = argv[1], sk, msg, pk, sig, out, dump, profile;
  Bytes seededQuery;
  bool regs = false;
  Word limit = maxSteps, stop = ~Word(0), sigBytes = 2752;
  ofstream hashes, trace;
  bool kg = kind == "keygen", sg = kind == "sign", vf = kind == "verify";
  if (!kg && !sg && !vf)
    throw runtime_error("unknown program");
  for (int i = 4; i < argc; i++) {
    string k = argv[i];
    if (k == "--regs") {
      regs = true;
      continue;
    }
    if (++i >= argc)
      throw runtime_error("missing value for " + k);
    string v = argv[i];
    if (k == "--steps")
      limit = min(number(v), maxSteps);
    else if (k == "--stop")
      stop = number(v);
    else if (k == "--secret")
      sk = v;
    else if (k == "--message")
      msg = v;
    else if (k == "--pk")
      pk = v;
    else if (k == "--signature")
      sig = v;
    else if (k == "--oracle-seed") {
      if (v.size() != 64 || v.find_first_not_of("0123456789abcdefABCDEF") != string::npos)
        throw runtime_error("--oracle-seed requires exactly 64 hex digits");
      seededQuery = input(v, 32);
    } else if (k == "--sig-size")
      sigBytes = number(v);
    else if (k == "--out")
      out = v;
    else if (k == "--dump")
      dump = v;
    else if (k == "--profile")
      profile = v;
    else if (k == "--hash-log")
      openlog(hashes, v);
    else if (k == "--trace")
      openlog(trace, v);
    else
      throw runtime_error("unknown option " + k);
  }
  Bytes raw = load(argv[2]), data = load(argv[3]);
  if (raw.size() % 4 || raw.size() + data.size() >= maxImage || sigBytes > 16384 || !sigBytes)
    throw runtime_error("invalid sizes");
  vector<Encoding> code;
  for (Word i = 0; i < raw.size(); i += 4)
    code.push_back(le(raw.data() + i, 4));
  vector<Word> visits(code.size());
  Bytes mem(memSize, 0);
  Word base = (memSize - data.size()) & ~Word(15);
  auto write = [&](Word a, const Bytes &v) { copy(v.begin(), v.end(), mem.begin() + a); };
  write(base, data);
  if (!vf)
    write(0, input(sk, 32, 0));
  if (!kg)
    write(48, input(msg, 32, 32));
  if (vf) {
    write(32, input(pk, 16));
    write(80, input(sig, sigBytes));
  }
  // Harvard code store, zeroed data memory and only the loader's x2.
  Word r[32] = {}, pc = entry, steps = 0, cycles = 0, blocks = 0, calls = 0;
  r[2] = base;
  const bool profiling = !profile.empty(), logging = hashes.is_open(), tracing = trace.is_open();
  const char *reason = "step-limit";
  Encoding insn = 0;
  // Every successful ordinary instruction advances the PC by four unless
  // the branch or jump handler supplies another address. Register zero is immutable.
  while (steps < limit) {
    if (pc == stop) {
      reason = "breakpoint";
      break;
    }
    if (pc < entry || pc % 4 || (pc - entry) / 4 >= code.size()) {
      reason = "fetch";
      break;
    }
    const Word idx = (pc - entry) / 4;
    insn = code[idx];
    if (profiling)
      visits[idx]++;
    // Decode standard RV64IM fields. The S and B formats repurpose rd.
    unsigned opcode = insn & 127, rd = (insn >> 7) & 31, funct3 = (insn >> 12) & 7,
             rs1 = (insn >> 15) & 31, rs2 = (insn >> 20) & 31, funct7 = insn >> 25;
    Word a = r[rs1], b = r[rs2], imm = sx(insn >> 20, 12), v = 0, next = pc + 4;
    if (tracing)
      trace << dec << steps << " " << hex << pc << " " << insn << " " << a << " " << b << "\n";
    // Charge one cycle up front. HASH replaces it with its exact block
    // charge and multiply/divide add three. A failed decode costs zero.
    steps++;
    cycles++;
    switch (opcode) {
    case 0x37: // LUI
      v = sx(insn & 0xfffff000, 32);
      break;
    case 0x17: // AUIPC
      v = pc + sx(insn & 0xfffff000, 32);
      break;
    case 0x6f: // JAL
      v = next;
      next = pc + sx(((insn >> 31) << 20) | (insn & 0xff000) | ((insn >> 9) & 0x800) |
                         ((insn >> 20) & 0x7fe),
                     21);
      break;
    case 0x67: // JALR
      if (funct3)
        goto illegal;
      v = next;
      next = (a + imm) & ~Word(1);
      break;
    case 0x63: { // Conditional branches
      if (funct3 == 2 || funct3 == 3)
        goto illegal;
      bool c = funct3 < 2 ? a == b : funct3 < 6 ? int64_t(a) < int64_t(b) : a < b;
      if (c != bool(funct3 & 1))
        next = pc + sx(((insn >> 31) << 12) | ((insn << 4) & 0x800) | ((insn >> 20) & 0x7e0) |
                           ((insn >> 7) & 0x1e),
                       13);
      rd = 0;
      break;
    }
    case 3: { // Loads
      if (funct3 == 7)
        goto illegal;
      unsigned n = 1u << (funct3 & 3);
      Word addr = a + imm;
      if (addr > memSize - n || addr % n) {
        reason = "load";
        goto done;
      }
      v = le(&mem[addr], n);
      if (funct3 < 3)
        v = sx(v, 8 * n);
      break;
    }
    case 0x23: { // Stores
      if (funct3 > 3)
        goto illegal;
      unsigned n = 1u << funct3;
      Word addr = a + sx(funct7 * 32 + rd, 12);
      if (addr > memSize - n || addr % n) {
        reason = "store";
        goto done;
      }
      for (unsigned j = 0; j < n; j++)
        mem[addr + j] = Byte(b >> (8 * j));
      rd = 0;
      break;
    }
    case 0x13:
    case 0x1b: { // Integer register-immediate instructions
      bool word = opcode == 0x1b;
      unsigned shift = (insn >> 20) & (word ? 31 : 63);
      if (word && funct3 != 0 && funct3 != 1 && funct3 != 5)
        goto illegal;
      switch (funct3) {
      case 0:
        v = a + imm;
        break;
      case 1:
        if ((word ? funct7 : funct7 >> 1) != 0)
          goto illegal;
        v = a << shift;
        break;
      case 2:
        v = int64_t(a) < int64_t(imm);
        break;
      case 3:
        v = a < imm;
        break;
      case 4:
        v = a ^ imm;
        break;
      case 5:
        if (word ? (funct7 != 0 && funct7 != 32) : ((funct7 >> 1) != 0 && (funct7 >> 1) != 16))
          goto illegal;
        v = (funct7 & 32) ? Word(int64_t(word ? sx(a, 32) : a) >> shift)
                          : ((word ? Encoding(a) : a) >> shift);
        break;
      case 6:
        v = a | imm;
        break;
      case 7:
        v = a & imm;
        break;
      }
      if (word)
        v = sx(v, 32);
      break;
    }
    case 0x33:
    case 0x3b: { // Integer register-register instructions, including M
      const bool word = opcode == 0x3b;
      const unsigned sh = b & (word ? 31 : 63);
      if (funct7 == 1) {
        if (word && funct3 >= 1 && funct3 <= 3)
          goto illegal;
        cycles += 3;
        if (word) {
          a = funct3 & 1 ? Encoding(a) : sx(a, 32);
          b = funct3 & 1 ? Encoding(b) : sx(b, 32);
        }
        switch (funct3) {
        case 0:
          v = a * b;
          break;
        case 1:
          v = Word((__int128(int64_t(a)) * int64_t(b)) >> 64);
          break;
        case 2:
          v = Word((__int128(int64_t(a)) * __int128(b)) >> 64);
          break;
        case 3:
          v = Word((__uint128_t(a) * b) >> 64);
          break;
        default:
          v = divop(a, b, funct3);
        }
      } else {
        if (funct7 != 0 && (funct7 != 32 || (funct3 != 0 && funct3 != 5)))
          goto illegal;
        if (word && funct3 != 0 && funct3 != 1 && funct3 != 5)
          goto illegal;
        switch (funct3) {
        case 0:
          v = funct7 ? a - b : a + b;
          break;
        case 1:
          v = a << sh;
          break;
        case 2:
          v = int64_t(a) < int64_t(b);
          break;
        case 3:
          v = a < b;
          break;
        case 4:
          v = a ^ b;
          break;
        case 5:
          v = funct7 ? Word(int64_t(word ? sx(a, 32) : a) >> sh) : ((word ? Encoding(a) : a) >> sh);
          break;
        case 6:
          v = a | b;
          break;
        case 7:
          v = a & b;
          break;
        }
      }
      if (word)
        v = sx(v, 32);
      break;
    }
    case 0x0f:
      if (funct3)
        goto illegal;
      rd = 0;
      break;
    case 0x73: { // EBREAK and the contest HALT and HASH supervisor calls
      if (insn == 0x00100073) {
        reason = "ebreak";
        goto done;
      }
      if (insn != 0x73)
        goto illegal;
      if (r[5] == 1) {
        reason = r[10] ? "halt-nonzero" : "success";
        goto done;
      }
      Word src = r[10], n = r[11], dst = r[12];
      if (r[5] != 0 || !n || n % 64 || n > memSize || src > memSize - n || src % 8 ||
          dst > memSize - 32 || dst % 8) {
        reason = "ecall";
        goto done;
      }
      Byte answer[32];
      if (seededQuery.empty())
        sha(&mem[src], n, answer);
      else {
        // Reuse the buffer, keeping the same prefix across calls of any length.
        // The guest's byte count, trace and block charge exclude this prefix.
        seededQuery.resize(32 + n);
        copy_n(&mem[src], n, seededQuery.begin() + 32);
        sha(seededQuery.data(), seededQuery.size(), answer);
      }
      if (logging)
        hashes << dec << calls << " " << hex << pc << " " << src << " " << dst << " "
               << hexbytes(&mem[src], n) << " " << hexbytes(answer, 32) << "\n";
      copy(answer, answer + 32, &mem[dst]);
      calls++;
      blocks += n / 64;
      cycles += 130 * (n / 64) - 1;
      rd = 0;
      break;
    }
    default:
      goto illegal;
    }
    if (rd)
      r[rd] = v;
    pc = next;
    continue;
  illegal:
    reason = "decode";
    cycles--;
    steps--;
    break;
  }
done:
  bool success = string(reason) == "success";
  if (!dump.empty())
    save(dump, mem.data(), mem.size());
  if (profiling) {
    ofstream p;
    openlog(p, profile);
    for (Word j = 0; j < visits.size(); j++)
      if (visits[j])
        p << hex << entry + j * 4 << " " << dec << visits[j] << "\n";
  }
  Word outStart = kg ? 32 : 80, outSize = kg ? 16 : sg ? sigBytes : 0;
  if ((logging && !hashes.flush()) || (tracing && !trace.flush()))
    throw runtime_error("trace write failed");
  if (success && !out.empty() && outSize)
    save(out, &mem[outStart], outSize);
  cout << "{\"program\":\"" << kind << "\",\"reason\":\"" << reason << "\",\"pc\":" << pc
       << ",\"word\":" << insn << ",\"steps\":" << steps << ",\"cycles\":" << cycles
       << ",\"compressions\":" << blocks << ",\"hash_calls\":" << calls << ",\"data_base\":" << base
       << ",\"bytes\":" << raw.size() + data.size();
  if (success && outSize) {
    Byte digest[32];
    sha(&mem[outStart], outSize, digest);
    cout << ",\"output_sha256\":\"" << hexbytes(digest, 32) << "\"";
  }
  if (regs) {
    cout << ",\"regs\":[";
    for (int j = 0; j < 32; j++)
      cout << (j ? "," : "") << r[j];
    cout << "]";
  }
  cout << "}\n";
  return 0;
} catch (const exception &e) {
  cerr << e.what() << "\n";
  return 2;
}
