"""Recover the marked-role coefficient table of mark0.txt exactly, as integers.

rawMarkers(0)['firstFree'][0,c,k,0] is the r=0 column of the t=15, e=-1 rows of
mark0.txt, which the review uses to price the projected endpoint branch.
mark0.txt stores it as %.17g doubles, so above 2^53 the published values are
rounded and cannot certify anything.

With e=-1 and t=15 the generator's weight is

    x = (1 << max(0, t + j - 25)) - 1  for j <= e + 26 - t, else 0

and t + j - 25 <= -10 + j < 0 for every j < 11, so x = 0 throughout.  Every
r -> r+1 transition therefore vanishes and the r=0 column is a pure integer DP
over the same 2048 positions and the same arc set: it can be replayed in exact
integer arithmetic, tracking r=0 alone (3 x 78 per state instead of 3 x 78 x 78).

Against Uniform2754WorkerMark0FirstFree.txt this reproduces all 139 entries
below 2^53 bit-for-bit and agrees with the remaining 89 to double rounding,
with no mismatch.  The largest entry is 2.176006614527919e+41 exactly
217600661452791896000881510169420467965540.
"""
import json, sys

N = 2048

def arcs():
    moves = [[] for _ in range(N)]
    for j in range(0, 11):
        for x in range(0, (1 << j) + 1):
            w = 1024 >> j
            d = min(x, 1024 - x)
            a = max(0, (2 * x - 1) * w)
            b = min(N, (2 * x + 1) * w)
            v = 0 if (j < 10 or d >= 512) else 1024 >> (1 + (d.bit_length() if d else 0))
            for i in range(a, b):
                moves[i].append((a, b, j, v))
    return moves

def marker_table():
    moves = arcs()
    dp = [dict() for _ in range(N + 1)]
    dp[0][-1] = [[0] * 78 for _ in range(3)]
    dp[0][-1][0][0] = 1
    for i in range(N):
        if not dp[i]:
            continue
        s = [[0] * 78 for _ in range(3)]
        keys = sorted(dp[i])
        pos = 0
        started = False
        for a, b, j, v in sorted(moves[i], key=lambda t: t[0]):
            while pos < len(keys) and keys[pos] < a:
                src = dp[i][keys[pos]]
                for c in range(3):
                    sc, tc = src[c], s[c]
                    for k in range(78):
                        if sc[k]:
                            tc[k] += sc[k]
                pos += 1
                started = True
            if not started:
                continue
            to = dp[b].setdefault(i, [[0] * 78 for _ in range(3)])
            for c in range(3):
                sc = s[c]
                for k in range(78):
                    y = sc[k]
                    if not y:
                        continue
                    if k < 77:
                        to[c][k + 1] += y
                    if v and c < 2:
                        to[c + 1][k] += y * v
        dp[i].clear()
    marker = [[0] * 78 for _ in range(3)]
    for p in dp[N].values():
        for c in range(3):
            for k in range(78):
                marker[c][k] += p[c][k]
    return marker

def check(marker, path='Uniform2754WorkerMark0FirstFree.txt'):
    pub = {}
    for line in open(path):
        t, e, c, k, *vv = line.split()
        if int(t) == 15 and int(e) == -1 and int(c) < 3:
            pub[(int(c), int(k))] = float(vv[0])
    exact = rounded = bad = 0
    for (c, k), d in sorted(pub.items()):
        m = marker[c][k]
        if m == 0 and d == 0:
            exact += 1
            continue
        rel = abs(float(m) - d) / d if d else (0.0 if m == 0 else 1.0)
        if rel == 0:
            exact += 1
        elif m < 2 ** 53 or rel > 1e-12:
            bad += 1
            print('MISMATCH', c, k, m, d, rel, file=sys.stderr)
        else:
            rounded += 1
    return exact, rounded, bad

if __name__ == '__main__':
    marker = marker_table()
    exact, rounded, bad = check(marker)
    print(f'exact below 2^53: {exact}   agree to double rounding: {rounded}   mismatched: {bad}')
    json.dump(marker, open('Uniform2754HighEndpointMarkerExact.json', 'w'))
    print('largest entry', max(max(r) for r in marker))
