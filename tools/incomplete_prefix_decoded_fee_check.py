"""Compare route-only fee recovery with each orientation of the release frame."""
count = 0
def prior(d):
    return 1 if abs(d)==1 else 2 if abs(d)==2 else 4
for c in range(2049):
    for move in range(-4,5):
        y=(c+move)%2049
        diff=(y-c+1024)%2049-1024
        assert diff==move
        for flip in (False,True):
            oriented=-move if flip else move
            assert prior(oriented)==prior(diff)
            count+=1
print(count, "route-only release fees checked")
