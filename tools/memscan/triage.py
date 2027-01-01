#!/usr/bin/env python3
# triage.py: static heaviness features per module of closure.txt (no Lean needed). Output triage.tsv
import re,os,csv
cl=[l.strip() for l in open('closure.txt')]
timed={r['module']:r for r in csv.DictReader(open('data/build_timings.csv'))}
pat={'decide':r'\bdecide\b','by_decide':r'by\s+decide','rfl':r'\brfl\b','simp':r'\bsimp\b','omega':r'\bomega\b','norm_num':r'\bnorm_num\b','maxrec':r'maxRecDepth','heartbeats':r'maxHeartbeats','native':r'native_decide','lit':r'\b\d{6,}\b','cases':r'\brcases\b|\bcases\b|\bobtain\b','interval_cases':r'interval_cases','fin_cases':r'fin_cases'}
out=[]
for m in cl:
    t=open(f'src/{m}.lean',errors='replace').read()
    f={k:len(re.findall(p,t)) for k,p in pat.items()}
    score=f['decide']*3+f['by_decide']*5+f['rfl']+f['interval_cases']*8+f['fin_cases']*8+f['maxrec']*10+f['heartbeats']*10+min(f['lit'],50)+f['omega']*0.5+f['simp']*0.2
    out.append((m,len(t),score,f,m in timed))
with open('triage.tsv','w') as o:
    o.write('module\tbytes\tscore\t'+'\t'.join(pat)+'\ttimed\n')
    for m,b,s,f,tm in out: o.write(f"{m}\t{b}\t{s:.1f}\t"+'\t'.join(str(f[k]) for k in pat)+f"\t{int(tm)}\n")
known=['Uniform2754PairedHighStep9','Uniform2754PairedHighStepU64','Alias29Check28B','Alias29Check28C','Alias29Check28D','Alias29Check28E','Alias29Check10B','Alias29Check15B']
d={m:(s,f) for m,b,s,f,tm in out}
for k in known: print(k,'score',round(d[k][0],1),{a:b for a,b in d[k][1].items() if b})
sc=sorted((s for _,_,s,_,_ in out),reverse=True)
print('score percentiles: max %.0f, p99 %.0f, p95 %.0f, p90 %.0f, median %.0f'%(sc[0],sc[len(sc)//100],sc[len(sc)//20],sc[len(sc)//10],sc[len(sc)//2]))
print('untimed modules:',sum(1 for *_,tm in out if not tm))
