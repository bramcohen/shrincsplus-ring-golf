"""The relative target bits and marker list fix the normalized role offset."""
from itertools import product
count=0
for cut in (36,40):
    for bits in product((0,1),repeat=44-cut):
        for source in (0,1,2048):
            w=source
            local=0
            for i,turn in enumerate(bits):
                q=2*local+1-turn
                sib=(2*w+1-turn)%2049
                assert q==(sib-source*2**(i+1))%2049
                w=(2*w+turn)%2049
                local=2*local+turn
                count+=1
print(count,"relative sibling positions")
