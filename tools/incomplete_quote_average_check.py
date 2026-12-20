from itertools import product,combinations,permutations
from math import prod,factorial
for n in range(5):
 for v in product([1,2,4,8], repeat=n):
  for d in range(n+1):
   cost=factorial(d)*sum(prod(a) for a in combinations(v,d))
   assert cost==sum(prod(a) for a in permutations(v,d))>=0
   for legal,ok in product([True,False],repeat=2):
    assert (cost if legal else 0)*int(ok)==(cost if legal and ok else 0)
print('quote OK')
