from pathlib import Path
import csv,hashlib,sys
table=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(table).hexdigest()=="58ecbfc97fa9346e151b6eecd47fb97c04f60606f3b00b5c9b37a741b2d75c71"
samples=Path(sys.argv[2]).read_bytes()
assert hashlib.sha256(samples).hexdigest()=="879b178cda5ae34b07dbfbfa5e730d123f31934e0132925ea229c0f5af4886b7"
records={r["module"]:r for r in csv.DictReader(table.decode().splitlines(),delimiter="\t")}
cases=[(c,m,int(raw),int(mini),int(d),float(b)) for c,m,raw,mini,d,b in map(str.split,samples.decode().splitlines()[1:])]
for c,m,raw,mini,d,b in cases:
    if m in records:
        r=records[m]
        print(m,raw,mini,d,r["raw"],r["after_dead_and_import_rewire"],r["after_indent"],r["live_decls"],r["dead_decls"],r["exact_ilean"])
print("SignLog",sum(m.startswith("SignLog") for m in records))
for label,group in [("shared",[r for r in cases if r[1] in records]),("missing",[r for r in cases if r[1] not in records]),("mixed",cases)]:
    raw=sum(r[2] for r in group)
    direct=sum(r[3] for r in group)
    conditional=sum(int(records[r[1]]["after_indent"]) if r[1] in records else r[3] for r in group)
    print(label,len(group),raw,direct,conditional)
