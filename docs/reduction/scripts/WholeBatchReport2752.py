"""Validate the four extra profile jobs and report individual prediction errors."""
from contextlib import redirect_stdout
from decimal import Decimal as D
from pathlib import Path
import runpy
import sys

reader = runpy.run_path(str(Path(__file__).with_name('WholeProfileReport2752.py')))
pilot = reader['pilot']
plan = [
    ('Contract',3,'63ea0320111abd7ca07951b9929a999838be879a95dd8a9cfaa1b397f8482acc',9856716800,'143.55'),
    ('Guard',4,'963defe8937f5f7dc56e40b04d2dfa3af289c5b61a5112ce333be447fa94386e',8942870528,'505.21'),
    ('Shape',2,'51ed90fca20940e900782ff241e12e4d8c6d30a920ea9a8066de86f313263740',8817254400,'248.77'),
    ('Walk',22,'2a3b30b213122648635558feffd18af3fd6c7755c5b4d11b8e9ab68da942cb3f',9683263488,'59.70'),
]

def score(path,spec):
    tag,n,digest,screen,prediction = spec
    with redirect_stdout(sys.stderr):
        wall,user,system,rss = pilot['measure'](path,(tag,n,digest),'WholeBatch')
    cat = reader['categories']((path/('WholeBatch'+tag+'.log')).read_text())
    body = pilot['clipped'](user,system)
    row = reader['record'](tag,cat,wall,body)
    errors = [abs(cat['type checking']-a*body) for a in (0,D('0.5'),1)]
    return row+[body-D(prediction),rss,rss-screen,int(rss>=10**10),*errors]

def main():
    if len(sys.argv)!=5:
        raise SystemExit('supply Contract Guard Shape Walk job directories, or - for an absent job')
    print('module','K_s','E_s','other_profiled_s','K_over_KE','wall_s','body_cpu_s','K_over_body',
          'body_delta_s','RSS_B','RSS_delta_B','at_least_10GB','K_err0_s','K_errHalf_s','K_err1_s',sep='\t')
    failed = False
    for arg,spec in zip(sys.argv[1:],plan,strict=True):
        if arg=='-':
            print(spec[0],'absent',file=sys.stderr)
            failed = True
            continue
        try:
            print(*score(Path(arg),spec),sep='\t')
        except (ValueError,OSError) as exc:
            print(spec[0],'unscored',exc,file=sys.stderr)
            failed = True
    if failed:
        raise SystemExit('incomplete batch')

if __name__=='__main__':
    main()
