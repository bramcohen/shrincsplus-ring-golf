"""Separate same-source dependencies from nonce-marked controls in untimed40b."""
from pathlib import Path
from decimal import Decimal as D
import csv, hashlib, sys

price, fresh, route, controls = map(Path,sys.argv[1:])
for path,digest in (
    (price,"5a3c927db7191254ceca5b449a6549055080c64491bcdd484d8229f4eb97be46"),
    (fresh,"fd58a5ddf7c5409af71a8a194a6276e018c87fca50a65bdfe32aa64469f54805"),
    (route,"c079de3be9c5a5e8bb6f9803c61690725ff1c808a5caff20adc7c50412bf1d21"),
    (controls,"4a44222af0c0e6196af5215fb213e14288e32c4bbd99a4e84bf5a3c090f43dc1"),
):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=digest:raise ValueError(path.name)
prices={m:(blob,D(t)+D("9.4")) for m,blob,k,t in map(str.split,price.open())}
labels={x["module"]:x for x in csv.DictReader(route.open(),delimiter=" ")}
job="P-20261231T052542-primary-untimed40b"
marked={v[0]:D(v[6]) for v in map(str.split,controls.read_text().split(job)[1].splitlines())
        if len(v)>6 and v[1]=="estimatedBody"}
rows={}
for l in csv.DictReader(fresh.open(),delimiter="\t"):
    if l["job"]!=job or l["status"]!="timed":continue
    m=l["module"]
    role=l["role"]
    cpu=D(l["cpu"])
    if m in rows or l["state"]!="build":raise ValueError(m)
    if m not in prices or m not in labels:
        print("unpriced",m)
        continue
    blob,pred=prices[m]
    r=labels[m]
    label=r["class"] if r["blob"]==blob else "changed"
    if label=="changed":print(label,m,role,cpu)
    if role=="target":
        if marked.pop(m)!=cpu:raise ValueError(m)
    elif label=="changed" or role!="dependency" or r["sha256"]!=l["sha256"]:raise ValueError(m)
    rows[m]=(role,label,cpu,pred)
if marked:raise ValueError(marked)
for role in ("dependency","target","all"):
    for label in ("Kernel","Tactic","Glue","Data","changed","all"):
        for group in ("all","Alias29Check","other"):
            v=[(a,b) for m,(j,c,a,b) in rows.items() if role in ("all",j) and label in ("all",c)
               and group in ("all","Alias29Check" if m.startswith("Alias29Check") else "other")]
            if v:
                cpu,est=map(sum,zip(*v))
                print(role,label,group,len(v),cpu,est,cpu-est)
