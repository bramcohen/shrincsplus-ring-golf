"""Measure the two unused Alt branches on the source selection."""
import re,subprocess
def git(*args):
    return subprocess.check_output(['git',*args])
ref='cae8a714ff'
files=['src/'+x+'.lean' for x in ('Alt130','Alt131Long','Digest')]
old=[git('show',ref+':'+f) for f in files]
for rev in [ref,'315d20a4c','6263f64d0','445934e31']:
    hits=git('grep','-lE','Alt130|Alt131Long',rev,'--','src/*.lean').decode().splitlines()
    assert [x.split(':',1)[1] for x in hits]==files
    assert [git('show',rev+':'+f) for f in files]==old
    print(rev,len(hits))
a,b,d=old
assert list(map(len,old))==[11648,11656,4975]
tail=b''.join(d.splitlines(True)[26:])
assert tail.startswith(b'namespace Alt130\n') and tail.rstrip().endswith(b'end Alt131Long')
for text in [a,b,tail]:
    body=b''.join(l for l in text.splitlines(True) if l and not l.startswith(
        (b'namespace ',b'end ',b'set_option ',b'open ',b'import ',b'/',b'--',b'#')))
    assert not re.search(rb'(?m)^(?:instance|attribute|notation|export|initialize|syntax|@\[)',text)
    print(len(text),len(body),len(re.sub(rb'\s+',b'',body)),
          len(re.sub(rb'\s+',b'',re.sub(rb'[A-Za-z_][A-Za-z_0-9]{3,}',b'xx',body))),
          body.count(b'by decide +kernel'),len(re.findall(rb'(?m)^theorem ',body)))
