import csv,re,sys,hashlib
from pathlib import Path
from statistics import median,quantiles
from collections import Counter
base=Path(sys.argv[1])
rows={r['module']:r for r in csv.DictReader(open(sys.argv[2]),delimiter="\t") if r["evidence"]=="exact" and r["buildManifest"]=="1" and r["timers"]=="1"}
groups="""paths SignLogCapChildReserve2752 SignLogCapMenuPath2752 SignLogOfferReserve2752 SignLogOwnerPaths2752 SignLogA5ChainTrace2752 SignLogCapCountRows2752
numeric SignLogHeapSchedule2752 SignLogTargetRate2752 Uniform2754ChainRadiusProofLateTable Uniform2754ChainRadiusProofLateTotal Uniform2754ChainRadiusProofLateForced Uniform2754ChainRadiusProofLateVacant
sums SignLogHT3WalkAll2752 SignLogHT3WalkBudget2752 SignLogHT3WalkInv2752 SignLogInstalledGridPair2752 Uniform2754ChainRimQuote Uniform2754ChainRimFees
replay SignLogCapPriced2752 SignLogOfferPrice2752 SignLogRowPriced2752 SignLogTargetReplay2752 SignLogTraceReplay2752 SignLogOwnerCharges2752
assembly SignLogCapMenuComplete2752 SignLogCapPaidWitness2752 SignLogOwnerInstalled2752 SignLogInstaller2752 SignLogHeapInstallLinks2752 SignLogTargetPaid2752"""
measured=[]
manifests={}
for line in groups.splitlines():
    c,*modules=line.split()
    for m in modules:
        r=rows[m]
        folder=base/r["job"]
        f=folder/(m+".lean")
        raw=f.read_bytes()
        sha=hashlib.sha256(raw).hexdigest()
        if folder not in manifests:
            with (folder/"MANIFEST.tsv").open() as mf:
                manifests[folder]={row["module"]:row for row in csv.DictReader(mf,delimiter="\t")}
        row=manifests[folder][m]
        assert sha==row["sha256"]==r["targetSHA256"] and row["state"]=="build"
        log=f.with_suffix(".log").read_text(errors="replace")
        (u,s),=re.findall(r"[\d.]+ real\s+([\d.]+) user\s+([\d.]+) sys",log)
        rss,=re.findall(r"(\d+)\s+maximum resident set size",log)
        u,s,rss=round(float(u)*100),round(float(s)*100),int(rss)
        assert [u,s,rss]==[int(r[k]) for k in ("userCs","systemCs","rssBytes")]
        text=raw.decode()
        while "/-" in text:
            prior=text
            text=re.sub(r"/-(?:(?!/-|-/)[\s\S])*-/", " ",text)
            assert prior!=text
        text=re.sub(r"--[^\n]*","",text)
        decls=re.findall(r"(?m)^[ \t]*(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*(theorem|lemma|def|abbrev|structure|inductive)\b",text)
        assert len(re.findall(r"\b(?:theorem|lemma|def)\b",text))==sum(k in ("theorem","lemma","def") for k in decls),m
        th=decls.count("theorem")+decls.count("lemma")
        assert th>0
        body=max(0,u-300)+max(0,s-640)
        measured.append([c,m,len(raw),th,decls.count("def"),len(decls)-th-decls.count("def"),u,s,rss,body,r["job"],sha])
with open(sys.argv[3],"x") as w:
    print("class module bytes proofs defs other userCs sysCs RSSbytes clippedCs job sha256".replace(" ","\t"),file=w)
    for a in measured:print(*a,sep="\t",file=w)
print(hashlib.sha256(Path(sys.argv[3]).read_bytes()).hexdigest())
def rates(measured):
    for key in ["all","paths","numeric","sums","replay","assembly"]:
        group=[a for a in measured if key=="all" or a[0]==key]
        def total(j):return sum(a[j] for a in group)
        t=total(3)
        k=total(2)/1000
        b=total(9)/100
        cpu=(total(6)+total(7))/100
        def spread(j,f):
            vals=[a[9]*f/a[j] for a in group]
            x,y,z=quantiles(vals,n=4,method="inclusive")
            return "/".join(f"{n:.3f}" for n in (x,y,z))
        print(key,total(2),t,total(4),round(cpu,2),round(b,2),*[round(x,4) for x in (cpu/t,cpu/k,b/t,b/k)],spread(3,.01),spread(2,10),round(max(a[8] for a in group)/2**30,3))
rates(measured)
for a in measured:
    c,m,n,t,d,o,u,s,r,b,j,h=a
    print(f"| {c} | {m} | {n} | {t} | {d} | {u/100:.2f} | {s/100:.2f} | {r} | {b/100:.2f} |")
