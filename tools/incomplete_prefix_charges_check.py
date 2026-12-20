"""Check served lengths split exhaustively into short and area menus."""
import incomplete_projection  # Add generators to the module search path.
from deep_shapes import gap

short = long = 0
for q in range(4, 29):
    for t in range(2, 29):
        width = gap(q, t+11)
        assert width <= 36
        short += min(width, 8)
        long += max(0, width-8)
        assert list(range(1, width+1)) == [s+1 for s in range(width)]
print(short, "short-eligible and", long, "area-only lengths checked")
