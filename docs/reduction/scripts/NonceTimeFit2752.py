"""Compare user and system costs within fixed module traces."""
from collections import defaultdict,Counter
from pathlib import Path
import numpy as np
import sys,hashlib
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="c2ff493ad80f4f973b932bfd817091e1e2ef90727d9f04a729b6bacf6309ed9b"
rows=[line.split() for line in raw.decode().splitlines()]
data=np.array([[float(v) for v in (u,s,*extra)] for m,j,u,s,tr,*extra in rows])
# user, sys, olean, ilean, RSS, reclaims, faults, block input, voluntary, involuntary
data[:,:2]/=100
idx=defaultdict(list)
for i,(m,j,u,s,tr,*_) in enumerate(rows):
    idx[m,tr].append(i)
def stats(X):
    with np.errstate(invalid="ignore"):print("correlations",np.round(np.corrcoef(X.T)[1],3))
    print("r2",*[round(1-np.sum((X[:,1]-X[:,cols]@np.linalg.lstsq(X[:,cols],X[:,1],rcond=None)[0])**2)/np.sum(X[:,1]**2),4) for cols in ([5],[6],[9],[5,6,9],[0,2,3,4,5,6,7,8,9])])
print("all",data.shape,"means",data.mean(axis=0))
print("medians",np.median(data,axis=0))
stats(data-data.mean(axis=0))
groups=[data[i] for i in idx.values() if len(i)>1]
print("trace",len(idx),len(groups),sum(map(len,groups)))
if groups:
    stats(np.vstack([X-X.mean(axis=0) for X in groups]))
    print("fast slow",*[np.median([X[fun(X[:,0]+X[:,1])] for X in groups],axis=0) for fun in [np.argmin,np.argmax]])
print("counts",Counter(len(i) for i in idx.values()))

import csv
p=Path(sys.argv[2]).read_bytes()
assert hashlib.sha256(p).hexdigest()=="2eae5e1e7d0109952dc58d2c02c4b8261f21b049b215a877b225f06f6e6ffab0"
info={r["module"]:r for r in csv.DictReader(p.decode().splitlines(),delimiter="\t")}
X=np.array([[len(info[r[0]]["oldDirect"].split()),int(info[r[0]]["oldCount"]),int(info[r[0]]["knownBytes"])/2**30] for r in rows])
def fit(X,y):
    X=X-X.mean(axis=0)
    y=y-y.mean()
    print("R2",*[round(np.corrcoef(x,y)[0,1]**2,5) for x in X.T],"slopes",np.round((X.T@y)/(X**2).sum(axis=0),4))
    coeff=np.linalg.lstsq(X,y,rcond=None)[0]
    print("multiple",np.round(coeff,5),round(1-np.sum((X@coeff-y)**2)/np.sum(y*y),4))
fit(X,data[:,1])
# Frisch-Waugh residualization by job.
Z=np.column_stack((X,data[:,1]))
jobs=defaultdict(list)
for i,r in enumerate(rows):jobs[r[1]].append(i)
for js in jobs.values():Z[js]-=Z[js].mean(axis=0)
fit(Z[:,:3],Z[:,3])
print("tallies",[(k,sum(int(r[k]) for r in info.values())) for k in ["oldCount","knownCount","knownBytes","dropped","knownDropped","knownDroppedBytes","observedDroppedBytes"]])
