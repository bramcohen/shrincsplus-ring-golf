"""Check joint bills under repeated run and repair projections."""
from itertools import product

count = 0
for a,b,c in product(range(1, 5), repeat=3):
    for limit in range(a+b+c):
        triples = [(i,j,k) for i,j,k in product(range(a),range(b),range(c)) if i+j+k <= limit]
        total = sum((1+i)*(1+j)*(1+k) for i,j,k in triples)
        run = sum(i+1 for i in range(a))
        repair = max(sum(j+1 for j in range(b) if i+j<=limit) for i in range(a))
        continuation = max(sum(k+1 for k in range(c) if i+j+k<=limit)
                           for i,j in product(range(a),range(b)))
        assert total <= run*repair*continuation
        count += 1
print(count, "joint bills")
