# Successful lower path on the log signer

## Approach

Enter the lower path with the three instructions executed on status one.
Transport the installed path while tracking the single return register of
the common divider. Apply the reveal transport on reaching a reveal PC.

## Estimate

The control-flow check in scripts/SignLogPath2752.py finds 160 path
words, 18 divider words and six return sites. All are unchanged. The HT0
failure jump at 0x1f84 changed, but neither taken branch of the status-one
dispatch lands on it. The original instruction and cost bounds therefore
remain sufficient.

## Proof

Partition the program counters into the three paths, the divider and
the previously certified reveal windows. At a divider PC require the
masked x1 link to point into a path. Check the link when entering the
divider, retain it through the arithmetic and branch steps, and consume
it at the indirect return. Outside the divider ordinary successors either
stay on the path, enter the divider by a call, or reach a reveal window.
After that point the direct transport lemma applies to any remaining
ordinary steps. Apply the resulting transfer to the original path proof
from the selected dispatch. Then use the reveal and advance lemmas and
the existing handoff assembly. The tree search must still supply the
status and its pair, trail and digit data.

The report form uses the same frame on entry, return and handoff. Apply
the route movement lemma directly to the expanded frame, including the
log words. At HT2 and HT1 the saved packed index gives the shift argument
for the next tree. HT0 supplies the ring entry and final cursor. This
avoids any assumption that the log is in the original retained region.
