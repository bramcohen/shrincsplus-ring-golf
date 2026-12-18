from pathlib import Path
import concurrent.futures,subprocess,time,os,signal
root=Path(__file__).resolve().parent
def cmd(pid):
    return subprocess.run(['ps','-p',str(pid),'-o','command='],capture_output=True,text=True).stdout
parent=25385
assert 'for n in {8..28}' in cmd(parent) and 'full17' not in cmd(parent)
assert 'qm17u64.csv' in cmd(44204)
os.kill(parent,signal.SIGSTOP)
def go(n):
    while (root/'held.json').exists():time.sleep(20)
    out=root/f'full{n}.out'
    if n==17:
        while 'qm17u64.csv' in cmd(44204):time.sleep(4)
    else:
        with out.open('wb') as stdout,(root/f'full{n}.pages').open('wb') as stderr:
            subprocess.run([root/'replayDraft','--collapsed',root/'samewidth','28',*[root/'fullcells'/f'qm{n}u{u}.csv' for u in (16,32,64)]],env=dict(os.environ,UNIFORM2753_TRACE='1'),stdout=stdout,stderr=stderr,check=True)
    expected=[s for s in (root/'collapsed.out').read_bytes().splitlines() if s.startswith(f'{n} '.encode())]
    assert len(expected)==3 and out.read_bytes().splitlines()==expected
    with (root/'replayed.log').open('a') as f:print(n,'matched',file=f)
    if n==17 and 'for n in {8..28}' in cmd(parent):
        os.kill(parent,signal.SIGKILL)
with concurrent.futures.ThreadPoolExecutor(3) as workers:
    list(workers.map(go,range(17,29)))
