# Reader replay inventory at f6057d324

W21.111 checks the Python evidence against README and the cited
notes. No Lean builds or benchmark extrapolations enter this audit.
All price deltas are zero. Use the 87 new manifest tables together
with their corresponding scripts and notes if importing this work.

The branch had 92 reader scripts and six registered checks.
The update registers the other 86 plus ReaderPrograms2752.
All 93 pass manifest and citation validation. From a shell run

~~~sh
python3 -I -B tools/replay_notes.py --check $(python3 -I -B -c 'from pathlib import Path
print(*(p.stem for p in Path("docs/reduction/scripts").glob("Reader*.py")))')
~~~

For a shell without word splitting use the following Python command
to replay the new runnable subset, assuming all 19 listed Git
revisions are present. Run it with python3 -I -B on stdin.

~~~python
import subprocess, sys, tomllib
from pathlib import Path
p = Path("docs/reduction/replay.toml")
now = tomllib.loads(p.read_text())
old = tomllib.loads(subprocess.check_output(["git","show","f6057d324:"+str(p)]).decode())
names = [n for n,v in now.items() if n.startswith("Reader") and n not in old
         and ("lines" in v or "line_count" in v)]
subprocess.run([sys.executable,"-I","-B","tools/replay_notes.py",*names],check=True)
~~~

All 49 new runnable entries passed in batches. Fifteen helpers
are checked through ReaderPrograms2752. The remaining 23 entries
identify absent external snapshots such as the project sizes,
overlay, timing files and intermediate minifier trees. They are
skips. A match is limited to the script assertions and the
specified reference lines or digest. Indexing these scripts gives
no new credit for earlier resource estimates.

## Inherited checks

Five of the six inherited reader checks passed on this branch.
ReaderRowsShortLog2752 stops in the uncapped digest assertion in
Uniform2754WorkerThreeLogTail2752.machine. When SignLogCode2752
exists it takes precedence over SignLogImage2752. This branch
already contains the capped 32024 bytes with SHA-256
eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3.
The replay starts at the uncapped 32024 bytes with SHA-256
955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5.

At main 1c37db3f2295bb15074ce1b23556db22157264b1 the source
SignLogImage2752 supplies that uncapped input. Replaying there
reproduced all 15 lines with the original stream SHA-256
2713be75159bb2fcf460e731f3f4df9388b1a7f2c6dd4ab6ad22b94239fe9383.
Keep both image assertions. No shared helper was changed.

Whole-branch validation also has 79 missing SignLog manifest
entries outside the reader set. These missing paths are absent
at the cited main revision. This report concerns the reader
inventory only.
