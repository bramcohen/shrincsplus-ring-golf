"""Check the common insertion proofs and count only duplicate subproofs."""
from pathlib import Path
from hashlib import sha256
import sys
import re
import difflib

assert __debug__
p = Path(sys.argv[1])
def source(k,d):
    data = (p/('SignLog'+k+'2752.lean')).read_bytes()
    assert sha256(data).hexdigest()==d
    return data.decode()
boot = source('BootPair','808558fd41c7147764babbeeadfb2501e15d4a796196f3d63d75d632b1d3009d')
names = (p/'names.tsv').read_bytes()
assert sha256(names).hexdigest()=='327ca0f3daa4748a103daec05655318653712703dabecf403faaf94c6268e50d'
labels = {l.split()[2] for l in names.decode().splitlines() if l.startswith('label ')}
total = 0
for k,t,d in [('HT3WalkMatchInsert','match_insert','9ac1826b48421a70f43f0a0b460a96d60d8cad4c43fb7c159efee505fc4fa84a'),
              ('HT3JoinMatch','match_one','6185a140c0f901f410626bed5ddb37cbfa79725212af84ac8988a8048dedfbeb')]:
    def block(s,end):
        i = s.index('  have d2 :',s.index('theorem '+t+' '))
        return s[i:s.index(end,i)].splitlines()
    a = block(source(k,d),'  refine ⟨v, kk,')
    b = block(boot.replace(t+'_writes ',t+' '),'  have ext :')
    match = difflib.SequenceMatcher(None,a,b,autojunk=False)
    kept = [l for i,j,n in match.get_matching_blocks() for l in a[i:i+n]]
    raw = ''.join(l.split('--')[0] for l in kept)
    words = re.sub(r"\w+'?",lambda m:'' if m[0] in labels else m[0],raw)
    size = len(''.join(words.split()).encode())
    print(t,len(a),len(b),len(kept),size)
    total += size
local = (p/'locals.tsv').read_bytes()
assert sha256(local).hexdigest()=='d95b807fc847eb5679da3a467a8d625f99127898b3d3cf55a29721880de48305'
debit = sum(int(w[5]) for w in map(str.split,local.decode().splitlines())
            if w[1] in {'SignLogHT3JoinMatch2752','SignLogHT3WalkMatchInsert2752'})
print(total,debit,total-4300-debit)
