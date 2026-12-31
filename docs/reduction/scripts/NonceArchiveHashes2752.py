"""Resolve the frozen Untimed table Git blobs to raw SHA256."""
from pathlib import Path
import sys,subprocess,hashlib
table=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(table).hexdigest()=="b8a37f157f9df907c5660211821758c893f2d479fc01839a8998115afd3594da"
with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
    for m,h,*_ in map(str.split,table.decode().splitlines()):
        if h=="-":continue
        p.stdin.write((h+"\n").encode())
        p.stdin.flush()
        name,kind,n=p.stdout.readline().split()
        assert name.decode()==h and kind==b"blob"
        data=p.stdout.read(int(n))
        assert p.stdout.read(1)==b"\n"
        print(m,hashlib.sha256(data).hexdigest())
    p.stdin.close()
