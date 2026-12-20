"""Check the degree-zero constant and unordered marked pairs."""
from itertools import combinations
from math import prod

count = 0
for n in range(4, 29):
    for k in range(n+1):
        prices = [2**(i % 10)-1 for i in range(k)]
        assert sum(map(prod, combinations(prices, 0))) == 1
        assert sum(map(prod, combinations(prices, 2))) == (sum(prices)**2-sum(x*x for x in prices))//2
        count += 1
print(count, "constant terms checked")
