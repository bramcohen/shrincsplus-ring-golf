"""Count the reachable marked sites over wrapped intervals."""
for z in (0, 1, 1024, 2048):
    for j in range(12):
        starts = [(z*2**j+x) % 2049 for x in range(2**j)]
        local = {s for s in range(2049) if (s-z*2**j) % 2049 < 2**j}
        assert len(starts) == len(local) and set(starts) == local
print(48, "local interval counts checked")
