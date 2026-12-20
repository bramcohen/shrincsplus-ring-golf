"""Only the signed time differences from -8 to 9 enter terminal rates."""
from incomplete_terminal_round_check import marked, node

slots,steps=set(),set()
for a in range(9):
    for i in range(10):
        b,j=max(a-i,0),max(i-a,0)
        for r in range(2,29):
            slots.add((b,j,r))
            assert marked(a,r,i)==marked(b,r,j)
            if i<9:
                steps.add((b,j,r))
                assert marked(a,r,i+1)==marked(b,r,j+1)
        for e in (4,6,7,8):
            assert node(a,e,i)==node(b,e,j)
assert len(slots)==486 and len(steps)==459
print("486 power comparisons and 459 step comparisons")
