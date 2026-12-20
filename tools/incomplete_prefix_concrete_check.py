"""Compare the explicit grid dimensions and all area dimensions with the limits."""
import incomplete_projection  # Add generators to the module search path.
from deep_shapes import gap

count = 0
for q in range(4, 29):
    for t in range(2, 29):
        for length in range(1, gap(q, t+11)+1):
            h = min(35-t, 10-(length-1).bit_length())
            assert 0 < h <= 10 and t+11+h <= 46
            assert length <= 36 and length << h <= 1024
            count += 1
print(count, "concrete row dimensions checked")
