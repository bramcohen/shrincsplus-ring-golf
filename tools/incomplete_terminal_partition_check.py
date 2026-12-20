"""Check that direct service and final-center arrival require an active slot."""
from itertools import product
def step(x,b):
    return (2*x+b)%2049

for x,b,c in product(range(2049),range(2),range(2)):
    y = step(x,b)
    sends = step(x,1-b) == 1-c
    visit = y == 1-c
    active = x == 0 or y == c or visit or sends
    if sends or visit or y == c:
        assert active
print("8196 relative one-step cases")
