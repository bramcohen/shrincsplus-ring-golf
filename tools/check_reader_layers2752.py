"""Replay one tree of the ideal leaf program of Uniform2752ReaderPlaceLayers against a real sign.

`layerLeaves sk l t` (src/Uniform2752ReaderPlaceLayers.lean) is the leaf computation of tree `t` of
layer `l` that the chain placement uses. This script reads an rv-run hash log on stdin (lines
`calls pc src dst query answer`, see tools/rv-run.cpp --hash-log), keeps the one-block chain and
PRF queries of that layer and tree, and replays the ideal program against the logged answers:
coefficient requests (headers, seed words, counts per group of 12), chain starts
(`startOf`: the group polynomial at 22 (i % 12) + c + 1 mod P_F), every step's header,
node (`chainNodeOf` of the previous answer) and folded pair (the census row's pair of earlier
endpoints at depth width - 2 - step). It prints the number of mismatches.

usage: rv-run sign code.bin data.bin --secret S --message M --hash-log /dev/stdout |
         python3 -I -B tools/check_reader_layers2752.py LAYER TREE [SECRET-HEX]
The tree numbers a sign visits are the x11 values at the tree calls (place >> shift).
"""
import sys
L, T = int(sys.argv[1]), int(sys.argv[2], 0)
plain = 13 if L % 2 else 12
nchains = plain + 9
N = (512, 992, 512, 412)[L]
def width(c): return 54 if L % 2 == 0 else (42 if (L == 3 and c == 0) else 43)
pairs = (plain + 1) // 2
def offset(i): return ([0,2,3,5,1,4,0,2,4] if pairs == 6 else [0,2,4,5,1,3,0,3,6])[i] if i < 9 else 0
def delay(i): return 0 if i < 4 else (2 if i < 6 else 3)
def swap(i): return 1 if i in (5, 7) else 0
def schedule(i, j):
    t = delay(i)
    if j < t:
        if t == 3 and j == 0: return pairs + 2
        return pairs + (j - (t - 2) + swap(i)) % 2
    return (offset(i) + (j - t)) % pairs
def left(p): return 2*p if p < pairs else plain + 2*(p - pairs)
def table(ends, p):
    g = lambda k: ends[k] if k < len(ends) else 0
    return (g(left(p)), 0 if (p < pairs and plain <= 2*p + 1) else g(left(p) + 1))
def words(qhex):
    b = bytes.fromhex(qhex); return [int.from_bytes(b[8*i:8*i+8], 'little') for i in range(len(b)//8)]
def node_of(ahex):
    a = int.from_bytes(bytes.fromhex(ahex), 'little')
    return (a & ((1 << 121) - 1)) + (((a >> 128) & ((1 << 64) - 1)) % 131) * (1 << 121)
def lo0(x): return x & ((1 << 64) - 1)
def lo1(x): return (x >> 64) & ((1 << 64) - 1)
def hib(x): return (x >> 128) & 1
mine = []
PF = 131 * 2**121 - 33
SK = bytes.fromhex(sys.argv[3]) if len(sys.argv) > 3 else bytes(range(32))
SEED = [int.from_bytes(SK[16:24],'little'), int.from_bytes(SK[24:32],'little')]
starts = 0
for line in sys.stdin:
    f = line.split()
    if len(f) < 6 or len(f[4]) != 128: continue
    w = words(f[4])
    if w[1] != T: continue
    tag, layer = w[0] & 255, (w[0] >> 12) & 15
    if layer != L or tag not in (0, 1): continue
    kind = (w[0] >> 8) & 15
    if tag == 0 and kind != 0: continue
    mine.append((w, f[5]))
print('queries of layer', L, 'tree', T, ':', len(mine))
# replay the ideal program
k = 0; errs = 0; chain_q = 0; prf_q = 0
def bad(msg):
    global errs
    errs += 1
    if errs < 10: print('MISMATCH', msg)
for i in range(N):
    if i % 12 == 0:
        g = i // 12; calls = min(12, N - 12*g) + 1
        X = 0
        for c in range(calls):
            w, a = mine[k]; k += 1; prf_q += 1
            exp0 = 1 | (L << 12) | ((g % 4096) << 16) | ((c % 32) << 28)
            if w[0] != exp0 or w[1] != T or w[2:4] != SEED or w[4:8] != [0]*4:
                bad(f'prf leaf {i} call {c}: {w[0]:x} vs {exp0:x}')
            X += int.from_bytes(bytes.fromhex(a), 'little') << (256 * c)
        co = []
        for _ in range(2 * (calls - 1) + 1):
            co.append(X % PF); X //= PF
    ends = []
    for c in range(nchains):
        x = None
        for st in range(width(c) - 1):
            w, a = mine[k]; k += 1; chain_q += 1
            if x is None:  # chain start: startOf co i c = polyAt (22 (i % 12) + c + 1) co
                pt = 22 * (i % 12) + c + 1
                v = 0
                for cf in reversed(co): v = (cf + pt * v) % PF
                x = v % (1 << 129)
                starts += 1
            if c < plain: nodes = [x]
            else: nodes = [x, *table(ends, schedule(c - plain, width(c) - 2 - st))]
            mask = sum(hib(n) << j for j, n in enumerate(nodes))
            exp0 = (0 | (0 << 8) | (L << 12) | ((i % 4096) << 16) | ((c % 32) << 28) | ((st % 128) << 33) | (mask << 40))
            payload = []
            for n in nodes: payload += [lo0(n), lo1(n)]
            payload += [0] * (6 - len(payload))
            if w[0] != exp0 or w[1] != T or w[2:8] != payload:
                bad(f'leaf {i} chain {c} step {st}: hdr {w[0]:x} vs {exp0:x} payload_ok={w[2:8]==payload}')
            x = node_of(a)
        ends.append(x)
print('replayed: starts recomputed', starts, 'prf', prf_q, 'chain', chain_q, 'consumed', k, 'of', len(mine), 'mismatches', errs)
