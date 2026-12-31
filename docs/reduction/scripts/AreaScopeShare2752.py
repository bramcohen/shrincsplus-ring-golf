"""Price repeated initial commands in frozen bundles, preserving source order."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import subprocess
import sys
import re


def prefix(source):
    lines = iter(x for x in source.splitlines() if x and not x.startswith("import "))
    ns = next(lines,"")
    if not ns.startswith("namespace "):
        return ()
    commands = [ns]
    for line in lines:
        if not line.startswith(("open ","set_option ")) or line.endswith(" in"):
            break
        commands.append(line)
    return tuple(commands)


def main(window,sizes):
    assert __debug__
    assert sha256(window.read_bytes()).hexdigest()=="6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359"
    assert sha256(sizes.read_bytes()).hexdigest()=="430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13"
    size = {s.split()[0]:int(s.split()[1]) for s in sizes.read_text().splitlines()[1:]}
    ref = "315d20a4c"
    data = subprocess.check_output(["git","ls-tree","-rl",ref,"src/"]).decode()
    cmds = {}
    with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        for line in data.splitlines():
            m = re.search(r"src/(Uniform2754(?:Outside|ChainRim)\w*)\.lean$",line)
            if not m or "BinsU" in m[1] or size.get(m[1])!=int(line.split()[3]):
                continue
            cat.stdin.write((line.split()[2]+"\n").encode())
            cat.stdin.flush()
            src = cat.stdout.read(int(cat.stdout.readline().split()[2])).decode()
            assert cat.stdout.read(1)==b"\n"
            cmds[m[1]]=prefix(src)
    for family in ("ChainRim","Outside"):
        tally = Counter()
        for line in window.read_text().splitlines():
            prev = ()
            for name in line.split()[1:]:
                curr = cmds.get(name,()) if name.startswith("Uniform2754"+family) else ()
                count = 0
                for a,b in zip(prev,curr):
                    if a!=b:
                        break
                    if a.startswith(("open ","set_option ")):
                        count += len(a.encode())+1
                if count>32:
                    tally["pairs"] += 1
                    tally["net"] += count-32
                prev = curr
        print(family,sorted(tally.items()))


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
