"""Check correspondence of paired directions with the four flag bits."""
count = 0
for j in range(10):
    for source,targets in [(0,range(513,1025)),(2**j,range(512))]:
        for target in targets:
            direct = (1 if source==0 else 2)+(4 if target<512 else 8)
            flipped = (2 if source==0 else 1)+(8 if target<512 else 4)
            assert source != 0 if target < 512 else source == 0
            assert {direct,flipped} == {6,9}
            count += 1
assert [k for k in range(1,16) if bool(k&1)==bool(k&8) and bool(k&2)==bool(k&4)] == [6,9,15]
print(count, "edge direction checks")
