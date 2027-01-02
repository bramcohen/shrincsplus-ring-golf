"""Add shared prefix reuse to the split interval replay."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='cc01271f5d7c9fb3a467978c7aac870a65b3ef977f3f587d232f3742eefcbac0'
def sub(a,b):
 global s
 assert s.count(a)==1
 s=s.replace(a,b)
sub('        used = set()', '''        previous = {}
        ordinal = Counter()
        used = set()''')
sub('                    for m,role,older,shift,wt in terms:', '''                    old = previous.get(i,[]) if ordinal[i]%32 else []
                    ordinal[i] += 1
                    now = []
                    previous[i] = now
                    prefix = True
                    base = parts[0]
                    parts[0] = 0
                    for m,role,older,shift,wt in terms:''')
sub('                        parts[shift] += wt*bundle(*key)', '''                        tag = key,shift,wt
                        n = len(now)
                        if prefix and n<len(old) and old[n][0]==tag:
                            parts = list(old[n][1])
                            stats['saved']+=1
                            stats['savedSplits']+=width
                        else:
                            prefix = False
                            parts[shift] += wt*bundle(*key)
                            stats['executed']+=1
                            stats['executedSplits']+=width
                        now.append((tag,tuple(parts)))
                    parts[0] += base
                    stats['peakPayloadBits'] = max(stats['peakPayloadBits'],
                        sum(v.bit_length() for t in now for v in t[1]))''')
print(s,end='')
