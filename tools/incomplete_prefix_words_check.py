"""Check the injection swapping the exposed suffix with a fresh bit word."""
from itertools import product

count = 0
for length in range(8):
    for a in range(length+1):
        for n in range(length-a+1):
            images = set()
            for path in product(range(2), repeat=length):
                if sum(path[:a]) % 2:
                    continue
                for b in product(range(2), repeat=n):
                    swapped = path[:a]+b+path[a+n:]
                    word = path[a:a+n]
                    assert (swapped, word) not in images
                    assert swapped[:a]+word+swapped[a+n:] == path
                    images.add((swapped, word))
                    count += 1
print(count, "bit window exchanges checked")
