"""Generate the forward area modules of every lane (L, h, x) of a schedule table.

Usage: gen_all.py table.json outdir
table: {"template": {w S bits shift work len Q m}, "lanes": [{"L", "h", "base": [num, den],
"x": [num, den], "p", "tag"}, ...]}.  D is 8 for L <= 16 and 16 above.  Each lane gets the three
modules of side_gen.py, with prefix Uniform2754IncompleteAreaFwdL{L}H{h}{tag} and namespace
Uniform2754.AreaFwd.L{L}H{h}{tag}.  Writes outdir/MANIFEST.sha256 (one line per module) and prints
one JSON line per lane: L, h, tag, K, N, cap.
"""
import hashlib, json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    T = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    os.makedirs(out, exist_ok=True)
    tmp = os.path.join(out, '.params')
    os.makedirs(tmp, exist_ok=True)
    mods = []
    for lane in T['lanes']:
        L, h, tag = lane['L'], lane['h'], lane['tag']
        P = dict(T['template'])
        P.update(Lreal=L, h=h, p=lane['p'], D=8 if L <= 16 else 16,
                 lane={'base': lane['base'], 'x': lane['x']},
                 prefix=f"Uniform2754IncompleteAreaFwdL{L}H{h}{tag}",
                 ns=f"Uniform2754.AreaFwd.L{L}H{h}{tag}")
        pf = os.path.join(tmp, f"L{L}H{h}{tag}.json")
        json.dump(P, open(pf, 'w'))
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'side_gen.py'), pf, out],
                           capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"lane L={L} h={h} {tag}: {r.stderr[-400:]}")
        info = json.loads(r.stdout)
        mods += info['modules']
        print(json.dumps({'L': L, 'h': h, 'tag': tag, 'K': info['K'], 'N': info['N'], 'cap': info['cap']}))
    with open(os.path.join(out, 'MANIFEST.sha256'), 'w') as f:
        for m in mods:
            data = open(os.path.join(out, m + '.lean'), 'rb').read()
            f.write(f"{hashlib.sha256(data).hexdigest()}  {m}.lean {len(data)}\n")


if __name__ == "__main__":
    main()
