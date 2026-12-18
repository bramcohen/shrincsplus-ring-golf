from pathlib import Path
def cost(q,a,b,c):
    p=[1]+[0]*q
    for i in range(q):
        r=8 if i<a else 4 if i<b else 2 if i<c else 1
        for d in range(i+1,0,-1):p[d]+=p[d-1]*d*r
    return max((2*65536*134**d*x+2048**d-1)//2048**d for d,x in enumerate(p))
s=Path('Uniform2753IntegerPage.lean').read_text()
s='import Uniform2753IntegerPage\n'+s[s.index('namespace '):s.index('def eachPrice')]
s=s.replace('maxHeartbeats 750000','maxHeartbeats 5000000').replace('maxRecDepth 10000','maxRecDepth 20000')
s+='def pilotV (d : ℕ) := 65536 * 134^d\n'
for q,a,b,c in [(7,1,2,4),(28,1,1,6),(28,3,4,28)]:
    value=cost(q,a,b,c)
    s+=f'theorem pilot_{q}_{a} : integerPage {q} 1 pilotV {a} {b} {c} = {value} := by decide +kernel\n#print axioms pilot_{q}_{a}\n'
s+='end PacketCounts\nend\nend Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending\n'
Path('Uniform2753IntegerPilot.lean').write_text(s)
