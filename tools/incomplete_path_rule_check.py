"""Check indices and skipped words in the backward path recurrence."""
cases = 0
levels = []
for t in reversed(range(1, 45)):
    choices = []
    for j in range(min(11, 44-t)):
        r = t+j+1
        assert levels[j] == r
        if (r-1)//4 != (t-1)//4:
            choices.append(r)
    assert choices == [r for r in range(t+1, min(44, t+11)+1)
                       if (t-1)//4 < (r-1)//4]
    cases += len(choices)
    levels.insert(0, t)
assert levels == list(range(1, 45))
print(cases, "path hops checked")
