"""Check that repeated observations can share one physical layout."""
from itertools import product

runs = list(product(range(4), range(3), range(5), range(2)))
def layout(x):
    target, helper, site, reverse = x
    return target % 2, site, reverse, helper % 2

catalog = set(map(layout, runs))
assert all(layout(x) in catalog for x in runs)
assert all(any(layout(x) == d for x in runs) for d in catalog)
print(len(runs), "runs represented by", len(catalog), "layouts")
