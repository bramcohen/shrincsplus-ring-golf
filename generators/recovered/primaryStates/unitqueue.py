"""Local sequential verification queue. Only runs jobs with current immediate imports."""
import os,subprocess,sys,re,time,json,hashlib
from pathlib import Path
def proofs():
    last={}
    for line in Path('alias29_lean.jsonl').open():
        try:d=json.loads(line)
        except ValueError:continue
        if d['exit']==0 and not d.get('guard_hit'):
            last[Path(d['source']).stem]=d['sha256']
    return last
def checked(name,log):
    f=Path(name+'.lean')
    o=f.with_suffix('.olean')
    if not (f.exists() and o.exists() and name in log and hashlib.sha256(f.read_bytes()).hexdigest()==log[name]):return False
    l=Path(name+'.lean.log')
    return not l.exists() or not re.search('sorryAx|error:|panic|uses .sorry.',l.read_text())
def run(names):
    while names:
        log=proofs()
        previous=len(names)
        for name in names[:]:
            if checked(name,log):
                names.remove(name)
                continue
            f=Path(name+'.lean')
            if not f.exists():continue
            req=re.findall(r'^import (Uniform2754Chain(?:PrefixProof|OrderedProofNative)\w+)',f.read_text(),re.M)
            if not all(checked(dep,log) for dep in req):continue
            print('Checking',name,'remaining',len(names),flush=True)
            with open('/tmp/primaryStates/'+name+'.out','w') as trace:
                status=subprocess.run(['bash','alias29_test.sh',name],env=dict(os.environ,LEAN_RSS_LIMIT_KIB='13631488'),stdout=trace,stderr=subprocess.STDOUT)
            if status.returncode!=0 or not checked(name,proofs()):
                print('Needs attention',name,flush=True)
            names.remove(name)
            break
        if len(names)==previous:
            print('Waiting for dependencies',names[0],flush=True)
            time.sleep(60)
if __name__=='__main__':run(list(dict.fromkeys(s.strip() for p in sys.argv[1:] for s in Path(p).read_text().splitlines() if s.strip())))

