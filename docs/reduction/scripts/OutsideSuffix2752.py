"""Regenerate six outside packed tables from a common suffix sum."""
import re
import subprocess

S = 1<<48


def decode(line):
    if line.startswith("0x"):
        return int(line,16)
    n,x = re.search(r"read 49 (\d+) (0x[0-9a-f]+)",line).groups()
    z = int(x,16)
    word = last = 0
    for p in range(int(n)):
        tag,z = z%4,z>>2
        if tag==3:
            last,z = z%(2*S),z>>49
        else:
            last = (0,S,last)[tag]
        word += last << (49*p)
    assert z==0
    return word


def check(name,N,start,step,A,D):
    src = subprocess.check_output(["git","show",
        "315d20a4c:src/Uniform2754OutsideStored"+name+".lean"]).decode()
    body = re.search(r"^def (?:omitRow|wholeRow|denseRow|row) : ℕ → ℕ\n(.*?)  \| _ =>",src,re.S|re.M)[1]
    words = [decode(s) for s in re.findall(r"^  \| \d+ => (.*)$",body,re.M)]
    future = name=="FutureTable"
    omit = name=="ExceptionTable"
    tokens = [( ((2*x-1)<<(9-i))-start,
              (((2*x+1)<<(9-i))-start+step-1)//step,15 if future and i==6 else 1)
              for i in range(7 if future else 10) for x in range(2**i+1)]
    out = {}
    cost = changed = visits = 0
    for b in reversed(range(N)):
        live = [(l,j,v) for l,j,v in tokens if l<b*step+37 and b<j]
        for m in range(5 if omit else 1):
            diff = [0]*(b+1)
            for l,j,v in live:
                k = max(0,(l-37)//step+1)
                assert k<=b
                diff[k] += v*(S if j>=N else out[m,j][b+1])
            cost += len(live)
            row = [0]*(b+1)
            total = 0
            for p in reversed(range(b+1)):
                total += diff[p]
                bound = (A*total+D-1)//D
                if m:
                    bound = max(bound,S if b+4>=N else out[m-1,b+4][p])
                row[p] = min(S,bound)
            out[m,b] = row
            word = words[m*N+b]
            for p,x in enumerate(row):
                y = (word>>(49*p))%(2*S)
                assert x==y or y==S
                changed += x!=y
                if y!=S:
                    visits += len(live)
    for m in range(5 if omit else 1):
        assert out[m,0][0]==words[m*N]%(2*S)
    print(name,len(words),len(body.encode()),cost,visits,changed,out[0,0][0])


def main():
    assert __debug__
    check("ExceptionTable",40,0,12,30,2048)
    check("DepleteTable",40,0,12,30,2048)
    check("DepleteWholeTable",62,0,16,41,2048)
    check("FutureTable",62,0,16,28,2047)
    check("OverlapLeft",67,0,11,30,2048)
    check("OverlapRight",67,256,11,30,2048)


if __name__=="__main__":
    main()
