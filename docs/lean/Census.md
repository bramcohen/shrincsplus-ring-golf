# Leaf census

Run `python3 -I -B tools/census.py` to print a Markdown table measured
from the working checklist. Add `--since REV` for a comparison with
the tracked checklist at a commit, tag or branch. The tool reads Git
objects without changing the checkout. Both snapshots must pass the
current checklist validator.

Written counts all recorded SHAs. Built counts job records. Audited counts
independent SOUND verdicts. Checked requires all three. A nonempty risk
field counts as at risk. Blank and unassigned owners count as unowned.
These categories overlap. Changes are net differences, so a split can
increase the total even if no proof has been added. Counts reflect
checklist records and do not independently validate build artifacts.
