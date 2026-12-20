"""Check that a retained endpoint cannot match the next word's fresh arrival."""
def check():
    count = 0
    for i in range(1, 5):
        for j in range(9):
            for x in range(2**j + 1):
                if x == 2**j and (i == 4 or j != 0):
                    continue
                for s in range(4, 8):
                    h = s-i
                    low, high = 2**h, 2**(h+1)
                    if j <= h:
                        scale = 2**(h-j)
                        for d in range(scale):
                            z = ((1024+x)*scale+d-1024) % 2049
                            assert not low <= z <= high
                    else:
                        scale = 2**(j-h)
                        for z in range(low, high+1):
                            assert (1024+x-(1024+z)*scale) % 2049 >= scale
                    count += 1
    print(count, "next-word marker and arrival comparisons")
    from itertools import product
    count = 0
    for row in product(range(5), repeat=5):
        owners = {a for a, role in enumerate(row) if role in (1, 2)}
        live = {a for a, role in enumerate(row) if role == 2}
        repair = {a for a, role in enumerate(row) if role == 3}
        next_active = {a for a, role in enumerate(row) if role in (2, 4)}
        next_fresh = {a for a, role in enumerate(row) if role == 4}
        assert next_active-next_fresh == live
        assert (owners | repair).isdisjoint(next_fresh)
        count += 1
    print(count, "label handoffs")


if __name__ == "__main__":
    check()
