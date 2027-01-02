"""Price First after the Warm owner change. Use the two FirstMargin inputs."""
import contextlib
import io
from pathlib import Path
import runpy
import subprocess
import tarfile

with contextlib.redirect_stdout(io.StringIO()):
    data = runpy.run_path(str(Path(__file__).with_name("FirstMargin2752.py")))
reach, count = data["reach"], data["count"]
graph, raw, r4 = data["graph"], data["raw"], data["r4"]
base = set(data["base"] + data["walk"])
out, back = data["out"], data["back"]
Q = data["Q"]
extra = {"Uniform2752RetainAssembly"}
target = reach(base | out | extra, back)
old = reach(base, [])
x, y = count(r4, old-target), count(r4, target-old)
uncounted = count(raw, (target-old)-r4.keys())
print("R4 outgoing, incoming, missing incoming raw", x, y, uncounted)
for pct, cost in [(60, 800000), (75, 600000), (90, 400000)]:
    print(pct, int((Q(pct, 100)*x-y)*Q(39659039, 53402544))-cost-uncounted)


def git(*args):
    return subprocess.check_output(["git", *args])


start = "ecba966787f7ccbd62dc40f737bea8e0372f7aa5"
tip = "9016e1756c17d8729bb82883a879a02b7c47cee1"
paths = git("diff", "--name-only", start, tip, "--", "src").decode().splitlines()
header = runpy.run_path("tools/build.py")["header_imports"]
with tarfile.open(fileobj=io.BytesIO(git("archive", tip, *paths))) as arc:
    for f in arc:
        if f.isfile():
            body = arc.extractfile(f).read()
            graph[Path(f.name).stem] = [len(body), header(body.decode())]
for b in (base, base-{"Uniform2754ChainRadiusProofJointShiftDeck"}):
    assert target == reach(b | out | extra, back)
    wrong = reach(b | out, back)
    print("additional modules, R4 if RetainAssembly kept", len(wrong-target), count(r4, wrong-target))
    before = reach(b, [])
    print("baseline returns", len(before-old), count(r4, before-old))
    assert not old-before
print("consumers")
for m in sorted(target):
    for n in sorted(set(graph[m][1]) & (out | extra)):
        print(m, n)
