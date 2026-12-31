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

## W21.111 checks with shared external snapshots

The checkout-only skips remain. With shared inputs, 22 of 23
external scripts ran successfully. Use the argument orders and
pinned inputs from their cited notes. For CrossNames run the
transformation on the pinned signer screen first. Compare against
the published results as follows, omitting Reader and 2752.

* CheckedTree, Donors, Headers, Names, SmallBank, Terminals
  and TrimUses reproduced the published whole output digest
  on the selected run. Use --rows for the four lexical screens
  with that option. This tests the original Terminals mode.
* BankHalves, BundleAlias, CacheGenerate, CrossNames, LoadCut,
  Moments, Open and SmallGuard reproduced the cited internal
  digest in their output. The generated CrossNames program
  also matched its published program digest.
* DefaultProof reproduced 7871 and 10127 signer occurrences,
  82119 gross bytes and 38516 after exclusions. Holdout gave
  591234 and 612813 B with 276.326 and 298.921 s for all and
  the other 164. ImageSteps reproduced both raw and clipped
  pairs (2811,1702) and (5363,3223). RankCut reproduced 52143,
  48672 and 25771 B for StepsR6 through StepsR8. TransferRate
  reproduced the R and Trace differences −13.370 and +72.004 s
  at the published precision.
* PerModule now accepts the fixup schema only for the pinned
  permodule.tsv SHA-256
  08a46de578ccc52453a146e0b6508a4955ddfa2bf3770a57e4aa3575f1b2fbdc.
  The 1112 surviving Uniform2752 modules go from 16089192 B
  after fixup to 14748098 B after indentation. All 30 measured
  names remain outside this 10195-file inventory.
* ReportRescan now also accepts dead3.json SHA-256
  96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67.
  All 37 Product report lists agree. The sole candidate is
  still CoverageRun line 158 in Inline, as in W21.97.

ReportRepair needs the previous intermediate tree before report
cleanup. The current trees no longer contain that input. No new
claim is made for this superseded repair or for untested variants.
There are no price changes.

## W21.111 inventory integration check

The grouping script now uses git archive of 113930c70 to read the
historical Measure and Installed files. A plain directory glob
would miss these files on main. The entire grouping output is
byte-identical to the original, including the 38 changed groups.
The ten runnable entries which reach WorkerThreeColumns through
Python now declare their Git prerequisite. Its source pin 3390f1aff
is an ancestor of the main revision above.

In a temporary directory take main 1c37db3f2 Markdown, Python and
manifest files and apply only the new Reader Markdown, Python
and TSV paths from this branch. Preserve all existing files.
Append the 87 new manifest sections beginning at ReaderBinBalance2752.
The inventory check using tools/replay_notes.py --check passes
for 464 entries before this operation and 551 after it. With the
Git objects available but no src tree in the temporary directory,
ReaderGroups2752 and ReaderGuardCases2752 both pass. This checks
the manifest composition and those two replays only. It does not
establish that all referenced historical revisions will be
available to a shallow checkout.

## Executing reader checks with main sources

The pinned 1c37db3f2 overlay plus reader additions through
572f664c4 passes inventory validation at 553 total entries.
Across batches all 57 runnable reader entries pass. The initial
temporary tree omitted Alias29Alphabet and Alias29WaveNumbers.
Envelope and Sweep failed with missing files there. With the
original Alias29 sources restored from 1c37db3f2 both passed.
ReaderRowsShortLog also passed with the original main image.
The two newer entries WalkAudit and SplitAudit ran separately
on the updated overlay. This is a reader-only Python result,
with the local Git history available and no code built.
