"""Price regrouping existing certified rows, with no generated table output."""
import hashlib
import re
import subprocess

ref = '339386afd172a8757d2d44c12a1465f0d8a734ff'
prefix = 'Uniform2754ChainWarmProofTraceSlice'


def run():
    records = []
    for u,b in [(16,1),(32,1),(64,1),(16,7),(16,8)]:
        flat = b == 1 and u < 64
        total = body = proposed = tests = 0
        for q in range(29):
            name = f'{prefix}{u}B{b}Q{q}'
            src = subprocess.check_output(['git','show',f'{ref}:src/{name}.lean']).decode()
            assert src.count('decide +kernel') == q+1
            assert src.count('addOK ') == q+1
            total += len(src.encode())
            body += len(src[src.index('def family'):src.index('#print')].encode())
            cells = 0
            for n in range(q+1):
                if flat:
                    expr = f'warmRate {u} {b} {q} {n} 0'
                    assert f'def v{n} := {expr}\n' in src
                    assert f'def r{n} : Row := fun _ => v{n}\n' in src
                    assert f'flatRow a{u} b{u} {q} {n} v{n} (by decide +kernel)' in src
                    expr = 'fun _ => '+expr
                else:
                    expr = f'warmRow {u} {b} {q} {n}'
                    assert f'def r{n} : Row := {expr}\n' in src
                assert f'theorem p{n} : rowOK family {q} {n} r{n} = true :=' in src
                cells += len(f'(put {n} ({expr}) )') + len('(addOK ?_ )')
            family = re.search('def family := (.*)',src)[1]
            tactic = f'exact flatRow a{u} b{u} _ _ _ (by decide +kernel)' if flat else 'decide +kernel'
            fixed = (f'namespace Slice{u}B{b}Q{q}\ndef sheet : Sheet := (fun _ _ => 0)\n'
                     f'theorem bounds : layerOK ({family}) {q} sheet := by\n'
                     '  unfold layerOK sheet\n  refine (nilOK _ _)\n'
                     f'  all_goals {tactic}\n#print axioms bounds\nend Slice{u}B{b}Q{q}\n')
            proposed += cells + len(fixed.encode())
            tests += q+1
            records.append((name,q+1,cells,len(fixed.encode())))
        print(u,b,tests,total,body,proposed,body-proposed)
    print(hashlib.sha256(''.join('%s %d %d %d\n'%r for r in records).encode()).hexdigest())


if __name__ == '__main__':
    run()
