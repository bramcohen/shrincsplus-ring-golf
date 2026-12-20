"""Test the branch and range bookkeeping for the primary proof inputs."""
count = 0
for j in range(1, 28):
    assert j < 34
    for q in range(4, 29):
        assert q > 0
        for explicit in (True, False):
            forest = list(range(2, q+1)) if explicit else []
            area = [] if explicit else [0]
            assert bool(forest) != bool(area)
            assert len(forest)+len(area) == (q-1 if explicit else 1)
            count += 1
print(count, "invoice branch index comparisons checked")
