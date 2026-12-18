from pathlib import Path
s=Path('Uniform2754ChainRimPostLagGapFull.py').read_text()
s=s.replace('range(28,3,-1)','[23]+[q for q in range(7,29) if q!=23]').replace('==28\n','==40\n')
s=s[:s.index("for x,y in [(")]+"for x,y in ["+s[s.index("('const R eps="):]
s=s.replace("    (out/'all.cpp')",'''    src=src.replace('R p[80]={1};','if(j==32||j==33)cout<<"R "<<j<<" "<<recent<<" "<<high<<" "<<mid<<" "<<mass<<endl; R p[80]={1};')
    (out/'all.cpp')''')
s=s.replace('        assert len(result.stdout.splitlines())==40',"""        prof,rows=[],[]
        for l in result.stdout.splitlines():
            (prof if l.startswith('R ') else rows).append(l)
        assert len(rows)==40 and prof
        (out/f'prof_{u}_{q}').write_text(chr(10).join(prof)+chr(10))""").replace('for line in result.stdout.splitlines()', 'for line in rows')
exec(s)
