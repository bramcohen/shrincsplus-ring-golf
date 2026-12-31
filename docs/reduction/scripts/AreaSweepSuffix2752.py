"""Enumerate the nonzero-eligible reads for a dyadic area sweep."""


def start(r):
    return max(0,r-2*(r & -r))


def counts(g):
    rows = []
    for e in range(2048):
        a = start(e)
        c = max(0,a-g)
        active = [r for r in range(c,e) if r==0 or max(0,start(r)-g)<c]
        if c==0:
            kept = [0] if e else []
        else:
            kept = list(range(c,a+1))+[a+2**i for i in range((e & -e).bit_length())]
        assert kept==active
        rows.append((e-c,len(kept),int(c>0)))
    return rows


def main():
    assert __debug__
    for L in (9,16,24,32):
        for D in (8,16):
            S = 20
            end = 2049-L
            k = (end-1)//(S*D)+1
            regular = [min(i*S*D,2048) for i in range(1,k+1)]
            short = [end-i*S*D for i in reversed(range(k))]
            new = [0]+[(x+D-1)//D*D for x in short[:-1]]
            stops = new[1:]+[end]
            assert len(stops)==len(new)==k
            assert all(a%D==0 and a<b<=a+S*D for a,b in zip(new,stops))
            for y in range(end):
                j = sum(y>=b for b in stops)
                a = new[j]
                assert a<=y<stops[j] and a+D*((y-a)//D)==D*(y//D)
            rows = []
            for g in (L-1,L):
                side = counts(g)
                for stop in stops:
                    rows.extend(side[:stop])
            old,kept,positive = map(sum,zip(*rows))
            print(L,D,2*sum(regular),len(rows),old,kept,positive,old-kept,110*(old-kept))
    print("probe",list(map(sum,zip(*counts(32)[:1280]))))


if __name__=="__main__":
    main()
