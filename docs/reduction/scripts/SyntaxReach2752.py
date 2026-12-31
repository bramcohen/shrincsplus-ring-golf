"""Screen the exact source inventories charged before packaging."""
from collections import Counter
from hashlib import sha1, sha256
from pathlib import Path
import json
import re
import sys

pattern = re.compile(
    r'^\s*(?:(?:private|public|scoped|local|noncomputable|unsafe|protected)\s+)*'
    r'(elab_rules|elab|macro_rules|macro|syntax|initialize|#eval|partial def|implemented_by)\b')


def record(n, kind, blob, data):
    assert sha1(b'blob %d\0' % len(data) + data).hexdigest() == blob
    hits = [[i, m[1]] for i, line in enumerate(data.decode().splitlines(), 1)
            if (m := pattern.match(line))]
    return json.dumps([n, kind, blob, len(data), hits], separators=(',', ':')) + '\n'


def check(root, source=None):
    def read(name, pin):
        data = (root / name).read_bytes()
        assert sha256(data).hexdigest() == pin
        return data.decode().splitlines()

    new = read('new', '07c8d8e8a44404f058fe56d2a0c7ed18022254da9c70d50d541809f3f67f2d0c')
    signer = read('signer', 'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce')
    heads = read('provenance/headers', 'f8631ad3962f2c30b27a8eefc0d4eea8337a280b5f0735bdd1595489305bc24a')
    origins = read('provenance/sources.tsv', 'dff04be9cc5a80078c49c4268723dd0c48ae72cff7c0088800e99268a2b0b2ab')
    main = read('scan17', '77789d2e40272a0151ad057949a3d6843f4d71273bb4996dd48686d929dea6c4')
    ids = {n: ('written', b) for _, n, b, *_ in map(str.split, new)}
    ids.update({n: ('signer', b) for role, n, b, _ in map(str.split, signer) if role != 'extra'})
    for header, line in zip(heads, origins, strict=True):
        n, kind, _ = line.split()
        name, b, *_ = json.loads(header)
        assert n == name
        ids[n] = (kind if kind in ('generated', 'recovered-src') else 'S', b)
    assert len(ids) == 16027
    pin = 'fb48a117c2744aa0327fd5d74391f4ed143dcf8ab138b337b5a9532007b50eb9'
    if source is None:
        lines = read('all-commands', pin)
    else:
        data = ''.join(record(n, kind, b, (source / (n+'.lean')).read_bytes())
                       for n, (kind, b) in sorted(ids.items()))
        assert sha256(data.encode()).hexdigest() == pin
        lines = data.splitlines()
    inventory = {}
    counts = Counter()
    for n, kind, b, z, hits in map(json.loads, lines):
        assert ids.pop(n) == (kind, b)
        commands = [(i, t) for i, t in hits if t.startswith(('elab', 'macro', 'syntax'))]
        if commands:
            inventory[n] = (kind, z)
            counts.update(t for _, t in commands)
            print(n, kind, *commands)
    assert not ids
    names = set(re.findall(r'^- `(\w+)` line', '\n'.join(main).split('### `#eval')[0], re.M))
    print(counts, len(inventory), len(names & inventory.keys()))
    print('extra', sorted(inventory.keys() - names))
    print('bytes', sum(z for k, z in inventory.values()))


if __name__ == '__main__':
    check(*map(Path, sys.argv[1:]))
