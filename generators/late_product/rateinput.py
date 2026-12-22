from rates import *
n,u=map(int,sys.argv[1:3])
for b in ([3] if sys.argv[3:]==["last"] else range(3)):
    for i,o,t in itertools.product(range(2 if b else 1),range(2),range(3)):
        v=pieces(u,b,i,o,t)
        print(n,b,i,o,t,len(v))
        for (center,low,high,de,dl,extra),coef in v:
            print(coef,*center,*low,*high,de,dl,len(extra),*itertools.chain.from_iterable(extra))
