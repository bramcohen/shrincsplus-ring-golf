"""Additional bytes in cut lists and reference tuples after replacing private checks."""
from pathlib import Path
import sys
from collections import Counter
import re

rev = "6263f64d0"
pruned = {'6_16', '7_16', '8_16', '9_32', '10_32', '11_32', '26_32'}
folder = Path(sys.argv[1])
total = Counter()
cells = set()
for path in sorted(folder.glob('Uniform2752FinalPProductCell*Step*.lean')):
    name = 'src/' + path.name
    match = re.fullmatch(r'src/Uniform2752FinalPProductCell(\d+_\d+)Step\w+.lean', name)
    if not match or match[1] in pruned:
        continue
    cells.add(match[1])
    source = path.read_text()
    lines = source.splitlines(keepends=True)
    for i, line in enumerate(lines):
        found = re.fullmatch(r'    ⟨((?:s[FW]\d+_\d+, )+)trivial⟩\n', line)
        if not found or 'checkRange_of_cuts [' not in lines[i-1]:
            continue
        refs = found[1].split(', ')[:-1]
        cuts = list(map(int, lines[i-1].split('[')[1].split(']')[0].split(', ')))
        if len(cuts) != len(refs):
            raise ValueError((name, cuts, refs))
        assert '] 0 (by decide)' in lines[i-1]
        diffs = [b-a for a, b in zip([0] + cuts[:-1], cuts, strict=True)]
        assert min(diffs) > 0
        if cuts != [min(cuts[-1], j * cuts[0]) for j in range(1, len(cuts)+1)]:
            assert max(diffs) <= 255, name
            total.update(irregular=1, extra=2 * len(diffs))
        assert len(set(refs)) == len(refs)
        for ref in refs:
            assert source.count('private theorem ' + ref + ' :') == 1
        total.update(groups=1, leaves=len(refs), tuple_bytes=len(line.encode()),
                     cut_bytes=len(lines[i-1].encode()))
assert cells
print(len(cells), total)
