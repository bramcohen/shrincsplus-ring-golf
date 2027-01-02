"""Count the checks left by pointwise rate transfer after date seven."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_projection_2752 import ENDS, P, original, shared
from size_projection_suffix_2752 import GROUPS


def main():
    keys = [(t, d) for t in range(8, 41) for d in (2049, 1024, 1023)]
    assert all(original(16, t, d) == shared(16, t, d) for t, d in keys)
    assert original(16, 7, 2049)[0] == 0 < original(32, 7, 2049)[0]
    print("points", len(keys), "counterexample", original(32, 7, 2049)[0])
    for groups in (ENDS, GROUPS):
        steps = cells = 0
        for j, ends in enumerate(groups, 32):
            for t in range(j+1):
                copies = len(ends)*(3 if t < 8 else 1)
                steps += copies
                cells += copies*len(list(P.cases(j, t)))
        print("groups stages cells", sum(map(len, groups)), steps, cells)


if __name__ == "__main__":
    main()
