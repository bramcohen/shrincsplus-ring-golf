from fractions import Fraction as F

for q in range(4, 29):
    for k in range(q+1):
        exact = [F(r*k+1, 37) for r in range(q+1)]
        upper = [x + F(1, 1024) for x in exact]
        marks = [F(k-r+1, 23) if r <= k else 0 for r in range(q+1)]
        def dot(prices):
            return sum(x*y for x, y in zip(prices, marks))
        assert dot(exact) <= dot(upper)
        assert 2*sum(dot(exact)*i for i in range(k+1)) <= 2*sum(dot(upper)*i for i in range(k+1))
print("all load and secondary sizes checked")
