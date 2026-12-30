"""Generate a partition of the nine independent Trim checks. No Lean invocation."""
import argparse
from hashlib import sha256
from pathlib import Path

NS = 'Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion'
ROUTES = {500:184, 501:368, 502:406, 503:426, 511:184, 512:330, 513:346, 523:286, 900:184}


def module(imports, scope, lines):
    return ('\n'.join('import '+i for i in imports) + f'''

/-! ShrinkTrimSlice2752.py, independent Trim checks. -/
namespace {NS}{scope}
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

''' + '\n'.join(lines) + f'\nend {NS}{scope}\n').encode()


def generate(width, batch):
    if min(width,batch) < 1:
        raise ValueError('positive slice width and rows per module required')
    files = {}
    counts = []
    imports = ['ShrinkTrimPanels2752']
    proofs = []
    for bank,size in ROUTES.items():
        i,j = divmod(bank%100,10)
        early = bank==900
        loss = 0 if early else min(j,2) if i==0 else 3 if j<=2 else 4
        N,C = 34-loss,6 if early else 35
        lane = 'Early34' if early else 'Late34'
        part = f'{lane}.TrimTree{bank}At0N{size}'
        x = 'Closed'+part+'.answer'
        y = 'out34' if early else f'(Cap.lookup 3 34 Early34.grid ({i}, {j}))'
        deps = ['ShrinkTrimSlice2752','Uniform2754RimArithmeticFusion'+part.replace('.','')+'Closed2752',
                'Uniform2754RimArithmeticEndInterval'+('Output' if early else 'Grid34')]
        scope = f'.Direct.B{bank}'
        prefix = f'ShrinkTrimB{bank}'
        groups = []
        seen = []
        for start in range(0,C,batch):
            lines = []
            for c in range(start,min(start+batch,C)):
                m = max(0,N+1-c)
                pieces = []
                for h in range(0,m,width):
                    hs = list(range(h,min(h+width,m)))
                    seen.extend((c,t) for t in hs)
                    leaf = f'r{c}h{h}'
                    lines.extend(['set_option profiler true in',
                                  f'theorem {leaf} : Direct.cells {x} {y} {c} {hs} = true := by',
                                  '  decide +kernel',f'#print axioms {leaf}'])
                    pieces.append(leaf)
                expr = pieces[0] if pieces else 'rfl'
                for leaf in pieces[1:]:
                    expr = f'Direct.cells_append ({expr}) {leaf}'
                lines.extend([f'theorem r{c} : Direct.row {x} {y} {c} {m} = true :=',
                              '  '+expr, f'#print axioms r{c}', ''])
            name = f'{prefix}At{start}Slice2752'
            files[name] = module(deps,scope,lines)
            groups.append(name)
        assert seen==[(c,h) for c in range(C) for h in range(35) if c+h+loss<=34]
        counts.append(len(seen))
        expr = f'Direct.panel_nil {x} {y} {N}'
        for c in reversed(range(C)):
            expr = f'Direct.panel_cons (N := {N}) r{c} ({expr})'
        name = prefix+'Panel2752'
        files[name] = module(groups,scope,[
            f'theorem verified : Direct.panel {x} {y} {N} (List.range {C}) = true :=',
            '  '+expr, '#print axioms verified'])
        imports.append(name)
        proofs.append(f'Direct.B{bank}.verified')
    assert counts==[630,595,561,561,528,528,496,496,195]
    files['ShrinkTrimComplete2752'] = module(imports,'',[
        'theorem completed34_by_rows : MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →',
        '    numerator c h = (get (lookup candidate78 c) h : ℤ) :=',
        '  completed34_of_panels', *('    '+p for p in proofs),
        '#print axioms completed34_by_rows'])
    return files


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--width',type=int,default=4)
    p.add_argument('--batch',type=int,default=4)
    p.add_argument('--out',type=Path)
    args = p.parse_args()
    files = generate(args.width,args.batch)
    manifest = ''.join(f'{sha256(data).hexdigest()}  {name}.lean\n'
                       for name,data in sorted(files.items())).encode()
    if args.out:
        args.out.mkdir()
        for name,data in files.items():
            (args.out/(name+'.lean')).write_bytes(data)
        (args.out/'SHA256SUMS').write_bytes(manifest)
    print('9 routes, 286 rows, 4590 cells,',len(files),'modules,',sum(map(len,files.values())),'bytes')
    print(sha256(manifest).hexdigest())


if __name__ == '__main__':
    main()
