"""Produce a fresh packaging overlay after all literal-based checks."""
from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess
import sys

def source(ref, name):
    return subprocess.check_output(['git', 'show', ref+':src/'+name+'.lean']).decode()

def words(text):
    code = text.split('def code :')[1].split('def payload :')[0].split('def image :')[0]
    return b''.join(bytes.fromhex(x)[::-1] for x in re.findall(r'0x([0-9a-f]+)',code))

def digest(data):
    return sha256(data).hexdigest()

def build():
    ref='e49efa6c654e6d78bd97e36a60c9b73b19b2342f'
    compact='e8da4100f729160e70c1694f580787afcab7289d'
    audit=source('1efcc8717b99a987329dd45ddb97996f32a19fa2','SignerLogReplay2752')
    old=source(ref,'SignImage2752')
    image=source(compact,'SignImage2752')
    log=source(ref,'SignLogCode2752')
    before,after=words(old),words(log)
    assert words(image)==before
    assert digest(before)=='e630c19ed85f6f5418311718c2673e8c75ec0f7f30905b6847806036c58da715'
    assert digest(after)=='eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3'
    a=list(struct.unpack('<7964I',before))
    b=list(struct.unpack('<8006I',after))
    changed=[i for i,x in enumerate(a) if x!=b[i]]
    decl=log[log.index('/-- The changed words'):log.index('theorem prefix_length')]
    assert changed==list(map(int,re.findall(r'\d+',decl.split(':=')[1])))
    assert len(changed)==134
    values=[b[i] for i in changed]+b[len(a):]
    for i,v in zip(changed,values):
        a[i]=v
    a.extend(values[len(changed):])
    assert a==b
    rows=[sum(x<<(32*j) for j,x in enumerate(a[i:i+64])) for i in range(0,len(a),64)]
    assert len(rows)==126
    assert b''.join(x.to_bytes(256 if j<125 else 24,'little') for j,x in enumerate(rows))==after
    fp=audit[audit.index('def patchRows'):audit.index('def edits')]
    edits='def edits : List Nat := ['+', '.join(hex(v) for v in values)+']\n\n'
    proposal=audit.split('theorem replay_eq : code =')[1].split(' := by')[0].replace('replayBlocks','blocks')
    log=log.replace(decl,'')
    first,end=log.index('def code :'),log.index('def image :')
    log='import Mathlib.Tactic.Eval\n'+log[:first]+fp+decl+edits+'def code : List (BitVec 32) :='+proposal+'\n\n'+log[end:]
    log=log.replace('#print axioms code_length','#print axioms patchRows\n#print axioms edits\n#print axioms code_length')
    log=log.replace('Standalone image module: it imports `SignImage2752` only (for the shared `payload`), not',
                    'Archive replay uses SignImage2752 and Mathlib.Tactic.Eval. It does not import')
    print('words',len(b),'changed',len(changed),'suffix',len(values)-len(changed))
    return {'SignImage2752':image,'SignerPayloadBlocks2752':source(compact,'SignerPayloadBlocks2752'),'SignLogCode2752':log}

outputs=build()
for name,s in outputs.items():
    print(name,len(s.encode()),digest(s.encode()))
if len(sys.argv)>1:
    dest=Path(sys.argv[1])
    dest.mkdir()
    for name,s in outputs.items():
        (dest/(name+'.lean')).write_text(s)
