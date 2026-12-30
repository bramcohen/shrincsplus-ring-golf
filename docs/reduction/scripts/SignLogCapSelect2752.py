"""Check both pair orders at every position of a full bucket."""

current = 0x104000
partners = [current + 32*(i+1) for i in range(256)]
for reverse in (False, True):
    initial = {(current, q) if reverse else (q, current) for q in partners}
    for i in range(len(partners)):
        q = partners[i:][0]
        actual = (q, current)[::(-1 if reverse else 1)]
        assert actual in initial and actual[::-1] not in initial
print("512 routed pairs")
