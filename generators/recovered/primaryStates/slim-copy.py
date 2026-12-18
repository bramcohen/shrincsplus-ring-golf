"""Build a single-consumer replacement without the full middle and last tables."""
from pathlib import Path
import re
def read(stem):return Path('Uniform2754Chain'+stem+'.lean').read_text()
def emit(key,*parts):
    s='\n'.join(parts).replace('LeanOnly6U16','SharedSix').replace('GatherSix','GatherCompactSix')
    imports=list(dict.fromkeys(re.findall('^import (.*)$',s,re.M)))
    s=re.sub('^import .*\n','',s,flags=re.M)
    Path('Uniform2753Slim'+key+'.lean').write_text(''.join('import '+m+'\n' for m in imports)+s)
a=read('PrefixProofLeanOnly6U16')
a=re.sub('^import Uniform2754Chain(?:PrefixProofDeckB[45]N6|PrefixProofIndexEnd6|FootprintRollFastTrial6)\n','',a,flags=re.M)
a=a[:a.index('def useDeck')]+a[a.index('def d0'):a.index('def terminals')]+a[a.index('def v7'):a.index('def joint')]+a[a.rindex('\nend\nend '):]
b=read('FootprintPortSix')
b=b.replace('import Uniform2754ChainPrefixProofLeanOnly6U16','import Uniform2754ChainPrefixProofLowSix')
b=b[:b.index('def lower')]+'def lower := Block4N6.prefixTable\ntheorem before : Port.Before lower 6 16 2 6 := Port.before_of_agrees Block4N6.prefixOK 6\n'+b[b.index('def middle '):]
b=b[:b.index('theorem pass ')]+b[b.index('theorem middle_agrees'):b.index('theorem ticket_ok')]+b[b.index('theorem valid_at'):b.index('#print axioms pass')]+b[b.rindex('\nend\nend '):]
price=read('PrefixProofLeanOnly6U16Price').split('\n',1)[1]
emit('Start','import Uniform2754ChainFootprintPortLateSix\nimport Uniform2754ChainPrefixProofIndexFinish',a,b,price)
pages=read('FootprintFourthPages').replace('import Uniform2754ChainFootprintPortSix','import Uniform2753SlimStart')
emit('Pages',pages)
step=read('FootprintFourthStep').replace('import Uniform2754ChainFootprintFourthPages','import Uniform2753SlimPages')
emit('Step','import Uniform2754ChainOrderedProofNativeQ6RaisedReady',step)
close=read('FootprintFourthClose').replace('import Uniform2754ChainFootprintFourthStep','import Uniform2753SlimStep').replace('import Uniform2754ChainPrefixProofLeanOnly6U16Price','')
emit('Paid',close,read('FootprintFourthPaid').split('\n',2)[2])
nine=read('OrderedProofNativeQ6RaisedReady').replace('import Uniform2754ChainOrderedProofNativeCombinedQ6C3\n','')
for t in (36,40,44):
    nine=re.sub(r'namespace FramesQ6T'+str(t)+'BP.*?end FramesQ6T'+str(t)+'BP\n','',nine,flags=re.S)
assert 'Block5N6' not in nine
emit('Nine',nine)
emit('Last','import Uniform2753SlimNine',step)
emit('Result',close.replace('SlimStep','SlimLast'),read('FootprintFourthPaid').split('\n',2)[2])
