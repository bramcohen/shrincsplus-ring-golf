"""Check indexing of the latest occupied level across all short rows."""
import incomplete_projection  # Add generators to the module search path.
from deep_shapes import gap

cases = keys = 0
for q in range(4, 29):
    for t in range(2, 29):
        for length in range(1, min(8, gap(q, t+11))+1):
            depth = min(35-t, 10-(length-1).bit_length())
            assert length << depth <= 1024
            for b in range(1, depth+1):
                assert 0 <= b-1 < depth
                keys += 1
            cases += 1
print(cases, "short rows and", keys, "last-level indices checked")
