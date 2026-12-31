"""Entry and file-size screen on frozen bundle plans, before packaging."""
from pathlib import Path
from hashlib import sha256
import sys

digests = {
    'Serial.283.tsv': '065040fa2ecd05390cbcabec89b58899ffa5f24e4ca6aaf07621317425c8ebd2',
    'Serial.371.tsv': 'ee7430e3ae9124a485c666ceac7254148f0c2ef3a3c8dfab117c43911232311d',
    'Serial.499.tsv': '6dec6e156cead8ed4c365b1f812dbd9e74e1b8278eab5486e9b5f5445a3a9e3d',
    'Serial.529.tsv': '1c5d8be6f5b6e6b3b075e03bd5c90ae06c35430b9f96032417580cc446e93340',
    'Trim.670.tsv': 'fa0e90b5b2e47476065f425beed01024383e1675ded5b45c642fb497abcb68ce',
}
for name,digest in digests.items():
    data = (Path(sys.argv[1])/name).read_bytes()
    assert sha256(data).hexdigest()==digest
    sizes, members = [], set()
    for i,line in enumerate(data.decode().splitlines()):
        fields = line.split('\t')
        assert fields[0]==f'B{i:03}' and len(fields)==(6 if name.startswith('Serial') else 7)
        sizes.append(int(fields[-3]))
        for m in fields[-1].split():
            assert m not in members
            members.add(m)
    assert len(sizes)==int(name.split('.')[1])
    entries = len(sizes)+3
    print(name,len(members),entries,1000-entries,max(sizes),sum(sizes),sum(sizes)-2**25)
