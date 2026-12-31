"""Lexical proof reuse candidates. No Lean, no proof equivalence claim."""
from collections import Counter, defaultdict
from hashlib import sha1, sha256
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
MAIN = 'cee444f0abf4f09f2509f38dac20fcf8d441ef0a'
PORTS = """
bramcohen/astra-w17-port-chain ddc0c08df48441a28386bf4645e1d006e87db718
bramcohen/astra-w19-port-int2 f480d41e26707500e8d8d0ca9d27c11e183e5109
bramcohen/astra-w19-port-outside e85aa9f81fa17b4b5b00b0e8e949add63bbe0091
bramcohen/astra-w20-port-rim e781fbca82732c97397cae7aae9c528a2d27a656
bramcohen/astra-w22-port-alias e5218de4e6e82e71d16cc62501eff15100042dc3
bramcohen/astra-w22-port-int1 bfbbe5383907729d046516b0179ff304c574e4c8
bramcohen/opus-b1-port-width e6368586a97723b0c9537e323794a23c1938072f
bramcohen/opus-d1-port-product 06edbfa74120a6f9eeb05b08af9955883157f93e
bramcohen/opus-e1-port-q6 a5e60680a81ae0fdf28d17f527768fbb7bc4440a
bramcohen/opus-g1-port-profile 2af9b43d8778163d786163faee96e1440eb182eb
"""
def git(*args):
    return subprocess.check_output(['git',*args],cwd=ROOT).decode().splitlines()


PINS = {
    'graph.tsv':'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc',
    'signer':'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce',
    'new':'07c8d8e8a44404f058fe56d2a0c7ed18022254da9c70d50d541809f3f67f2d0c',
    'all-commands':'fb48a117c2744aa0327fd5d74391f4ed143dcf8ab138b337b5a9532007b50eb9',
}


def roster(scope):
    for n,h in PINS.items():
        assert sha256((scope/n).read_bytes()).hexdigest()==h,n
    def lines(n):
        return [line.split() for line in (scope/n).read_text().splitlines()]
    graph = {n:xs for n,*xs in lines('graph.tsv')}
    todo = ['SecurityBands2752','SecurityClose2752']
    live = set()
    while todo:
        n = todo.pop()
        if n not in live:
            live.add(n)
            todo.extend(graph[n])
    live.update(n for k,n,*_ in lines('signer') if k != 'extra')
    live.update(r[1] for r in lines('new'))
    def name(path):
        return path[4:-5].replace('/','.')
    sources = {name(p):(m.split()[2],'main') for line in git('ls-tree','-r',MAIN,'src/')
               for m,p in [line.split('\t',1)] if p.endswith('.lean')}
    for row in PORTS.strip().splitlines():
        branch,rev = row.split()
        fork, = git('merge-base',MAIN,rev)
        for line in git('diff','--raw','--no-renames','--no-abbrev',fork,rev,'--','src/'):
            header,path = line.split('\t')
            if not path.endswith('.lean'):
                continue
            blob,action = header.split()[-2:]
            n = name(path)
            if action == 'D':
                sources.pop(n,None)
                continue
            if n in sources and sources[n][1]!='main' and sources[n][0]!=blob:
                print('overlap',n,sources[n][1],branch)
            sources[n] = blob,rev[:9]
            live.add(n)
    for n,k,blob,*_ in map(json.loads,(scope/'all-commands').read_text().splitlines()):
        if n in live and n not in sources:
            sources[n] = blob,'scope'
    print('roster',Counter(o for h,o in sources.values()),'live names',len(live))
    return sources,live


def stream(sources,scope):
    proc = subprocess.Popen(['git','cat-file','--batch'],cwd=ROOT,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    for n,(h,origin) in sorted(sources.items()):
        if origin=='scope':
            assert re.fullmatch(r'[\w.]+',n)
            b = (scope/'hand-src'/(n+'.lean')).read_bytes()
        else:
            proc.stdin.write((h+'\n').encode())
            proc.stdin.flush()
            oid,kind,size = proc.stdout.readline().split()
            b = proc.stdout.read(int(size))
            assert proc.stdout.read(1)==b'\n' and kind==b'blob'
        assert sha1(b'blob %d\0'%len(b)+b).hexdigest()==h,n
        if b'theorem ' in b or b'lemma ' in b:
            yield n,b.decode()
    proc.stdin.close()
    assert proc.wait()==0


# Blank comments without changing line or character offsets.
comment = re.compile(r'--[^\n]*|/-|"(?:[^"\\\n]|\\.)*"')
block = re.compile(r'/-|-/')
def clean(text):
    at = 0
    parts = []
    while m:=comment.search(text,at):
        parts.append(text[at:m.start()])
        at = m.end()
        if m[0].startswith('"'):
            parts.append(m[0])
            continue
        if m[0]=='/-':
            depth = 1
            while depth:
                stop = block.search(text,at)
                if not stop:
                    at = len(text)
                    break
                depth += 1 if stop[0]=='/-' else -1
                at = stop.end()
        parts.append(re.sub(r'[^\n]',' ',text[m.start():at]))
    return ''.join(parts)+text[at:]


commands = re.compile(r"^(?:(?:@\[[^\n]*?\][ \t]*)|(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+))*(?:(theorem|lemma)\s+([^\s:({\[]+)|(?:def|abbrev|instance|structure|class|inductive|opaque|alias|end|section|namespace|variable|omit|include|open|example|attribute|initialize|set_option|notation|syntax|export|macro|mutual|axiom|deriving|infix|prefix|postfix)\b|#|@\[)",re.M)
tokens = re.compile(r'"(?:[^"\\]|\\.)*"|«[^»]*»|[\w\u0300-\u036f\'!?]+|:=|=>|->|\S')
opening = dict(zip('({[⦃⟨',')}]⦄⟩'))
ident = re.compile(r"[\w\u0300-\u036f'!?]+$")


def boundary(s):
    level = pending = 0
    for tok in re.finditer(r'"(?:[^"\\]|\\.)*"|\blet\b|:=|[(){}\[\]⦃⦄⟨⟩]',s):
        x = tok[0]
        if x.startswith('"'):
            continue
        if x == 'let':
            if not level:
                pending += 1
        elif x == ':=':
            if not level:
                if not pending:
                    return tok
                pending -= 1
        else:
            level += 1 if x in opening else -1


def normalize(header):
    ts = tokens.findall(header)
    if ':' not in ts:
        return
    stack, closes = [],{}
    for i,x in enumerate(ts):
        if x in opening:
            stack.append(i)
        elif x in ')}]⦄⟩':
            if not stack or opening[ts[stack[-1]]] != x:
                return
            closes[stack.pop()] = i
    if stack:
        return
    out = []
    def walk(lo,hi,env,top=False):
        # Descend into delimiters with a copy of the current lexical mapping.
        i = lo
        quant = False
        while i<hi:
            x = ts[i]
            if x in ('∀','∃','fun','λ'):
                out.append(x)
                i+=1
                quant = True
                while i<hi and ident.fullmatch(ts[i]):
                    v = ts[i]
                    if v in ('in','with','from','where'):
                        break
                    a = '@'+str(len(out))
                    if v!='_':
                        env[v]=a
                    out.append(a)
                    i+=1
                continue
            if x in (',','=>','→'):
                quant = False
            if x == ':':
                top = False
                quant = False
            if x in opening:
                stop = closes[i]
                j = i+1
                out.append(x)
                if top or quant:
                    while j<stop and ident.fullmatch(ts[j]):
                        j+=1
                if j>i+1 and j<stop and ts[j]==':':
                    new = {}
                    for v in ts[i+1:j]:
                        a = '@'+str(len(out))
                        out.append(a)
                        if v!='_':
                            new[v]=a
                    walk(j,stop,env.copy())
                    env.update(new)
                else:
                    walk(i+1,stop,env.copy())
                out.append(ts[stop])
                i=stop+1
                continue
            out.append(env.get(x,x) if i==0 or ts[i-1]!='.' else x)
            i+=1
    walk(0,len(ts),{},True)
    return ' '.join(out)


def parse(module,text):
    c = clean(text)
    ms = list(commands.finditer(c))
    start, line = 0,1
    for index,m in enumerate(ms):
        if not m[1]:
            continue
        line += c.count('\n',start,m.start())
        start=m.start()
        stop = ms[index+1].start() if index+1<len(ms) else len(c)
        s = c[m.end():stop]
        if ':=' not in s:
            continue
        tok = boundary(s)
        if tok is None:
            continue
        body = s[tok.end():].strip()
        if len(body)<20:
            continue
        key = normalize(s[:tok.start()])
        if not key:
            continue
        length = sum(len(l.strip().encode())+1 for l in body.splitlines() if l.strip())
        raw = len(text[m.end()+tok.end():m.end()+tok.end()+len(s[tok.end():].rstrip())].strip().encode())
        context = re.findall(r'^(?:namespace|variable|open) .+$',c[:start],re.M)
        yield key, [module,line,m[2],length,raw,'private ' in m[0],sha256(' '.join(body.split()).encode()).hexdigest()[:12],sha256(' '.join(context).encode()).hexdigest()[:10]]


def main(scope,out):
    sources,live = roster(scope)
    print('roster digest',sha256(json.dumps(sources,sort_keys=True).encode()).hexdigest(),flush=True)
    groups = defaultdict(list)
    for n,text in stream(sources,scope):
        for key,entry in parse(n,text):
            entry.extend([sources[n][1],n in live])
            groups[re.sub(r'\bRankStepHoldsNarrow\b','RankStepHolds',key)].append(entry)
    print('declarations',sum(map(len,groups.values())),'groups',len(groups))
    with out.open('w') as f:
        for k,ls in groups.items():
            if len(ls)>1:
                print(json.dumps([k,ls],ensure_ascii=False),file=f)


def rank(path):
    results = []
    controls = []
    for line in path.read_text().splitlines():
        key,group = json.loads(line)
        xs = [x for x in group if x[-1]]
        if sum(x[3]>=1000 for x in xs)<2:
            continue
        rankpair = all(re.fullmatch('Uniform2752FinalPProductStepsR[678]N?',x[0]) for x in xs)
        meter = any(x[0].startswith('SignLogCapMeter') for x in xs)
        def order(x):
            if rankpair:
                # R7 keeps the parent. R6 and R8 share from Narrow.
                return (x[0].endswith(('R7N','R6','R8')),x[3])
            if x[2] in ('fresh_turn_counted','fresh_turn1') and not meter:
                return (x[2]!='fresh_turn_counted',)
            return (x[5],not x[0].startswith('SignLogCapMeter'),x[3],x[0],x[1])
        xs.sort(key=order)
        saving = sum(max(0,x[3]-96) for x in xs[1:])
        flags = ['same' if len({x[6] for x in xs})==1 else 'different']
        if any(x[5] for x in xs):
            flags.append('private')
        if len({x[7] for x in xs})>1:
            flags.append('context')
        if meter:
            flags.append('meter')
        item = saving,key,xs,flags
        (controls if rankpair else results).append(item)
    return sorted(results,reverse=True), sorted(controls,reverse=True)


def report(path):
    groups,controls = rank(path)
    print('groups',len(groups),'controls',len(controls))
    for title,items in [('Review',groups[:30]),('Controls',controls)]:
        print('## '+title+'\n')
        print('| Rank | Trial B | Keep | Other copies | Flags |')
        print('|---:|---:|---|---|---|')
        def describe(x):
            return f'`{x[0]}:{x[1]} {x[2]}` {x[3]}/{x[4]}'
        for i,(saving,key,xs,flags) in enumerate(items,1):
            print('|',i,'|',saving,'|',describe(xs[0]),'|',
                  ' and '.join(map(describe,xs[1:])),'|',', '.join(flags),'|')
        print()
        print('Trial sum',sum(x[0] for x in items))
        print('Identical-body subset',sum(x[0] for x in items if x[-1][0]=='same'))


def test():
    def sig(s):
        return normalize(s[:boundary(s).start()])
    assert sig('(x : Nat) (h : x = 1) : x = 1 := by') == sig('(z:Nat) (p:z=1):z=1:=by')
    assert sig('{x : Nat} : P x := by') != sig('(x : Nat) : P x := by')
    assert sig('(x : Nat) : P x := by') != sig('(x : Int) : P x := by')
    assert sig(': let z := 1; P z := by') != sig(': let z := 1; Q z := by')
    assert sig(': ∀ i j : Nat, i = j := by') == sig(': ∀ a b : Nat, a = b := by')
    assert sig('(x : T) : x.f = x := by') != sig('(x : T) : x.g = x := by')
    assert clean('/- test /- more -/ -/abc').strip() == 'abc'
    print('self-test passed')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    if sys.argv[1:]==['--self-test']:
        test()
    else:
        path = Path(sys.argv[2])
        if sys.argv[1]!='--report':
            main(Path(sys.argv[1]),path)
        report(path)
