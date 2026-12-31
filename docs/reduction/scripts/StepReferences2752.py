"""Additional bytes in cut lists and reference tuples after replacing private checks."""
from collections import Counter
import re
import subprocess

rev = "6263f64d0"
pruned = {'6_16', '7_16', '8_16', '9_32', '10_32', '11_32', '26_32'}
names = subprocess.check_output(['git', 'ls-tree', '-r', '--name-only', rev, 'src'], text=True)
total = Counter()
cells = set()
reader = subprocess.Popen(['git', 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
for name in names.splitlines():
    match = re.fullmatch(r'src/Uniform2752FinalPProductCell(\d+_\d+)Step\w+.lean', name)
    if not match or match[1] in pruned:
        continue
    cells.add(match[1])
    reader.stdin.write((rev + ':' + name + '\n').encode())
    reader.stdin.flush()
    size = int(reader.stdout.readline().split()[2])
    source = reader.stdout.read(size).decode()
    assert reader.stdout.read(1) == b'\n'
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
reader.stdin.close()
assert reader.wait() == 0
print(len(cells), total)
