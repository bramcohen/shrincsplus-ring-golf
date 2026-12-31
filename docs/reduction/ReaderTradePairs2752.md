# Matched trades on a common heavy scenario

Independent check for TradeRanks2752 at b53e92337 using
HeavyTrades2752 at 1b0abbca1. All deltas are final minus
initial. Use whole ticks for the search. A buy lowers the
bound. A spend increases it or leaves it unchanged. Time and
byte deltas are planning estimates only.

Take the split, both endpoints present and a 287-bracket
interpreter as the starting **scenario**. Hold the interpreter
allowance fixed. This is a comparison between options and is
not a claim that the project already uses this baseline.
The sweep sum and the special cell enter independently by
the large_rows argument in HeavyTrades. The buy and spend
flags are as follows.

| Flag | Direction | Change | Δ ticks | Δ s | Δ B |
|---|---|---|---:|---:|---:|
| B345 | buy | 287 to 345 | −40479 | +121 | 0 |
| B435 | buy | 287 to 435 | −49772 | +309 | 0 |
| B565 | buy | 287 to 565 | −50810 | +580 | 0 |
| S20 | spend | delete endpoint 20 | +3 | −1170 | −268230 |
| S13 | spend | delete endpoint 13 | +36688 | −1170 | −265119 |

Select one per family. Test the exact sum of ticks for
nonpositivity. Within that feasible set discard a pair only
if another is no worse in **each** quantity and strictly
better in at least one. S20 dominates S13 at every fixed buy.
The nondominated matched alternatives are

| Pair | Δ ticks | Δ s | Δ B |
|---|---:|---:|---:|
| B345 + S20 | −40476 | −1049 | −268230 |
| B435 + S20 | −49769 | −861 | −268230 |
| B565 + S20 | −50807 | −590 | −268230 |

For example B345 buys 5335126 − 5294647 ticks for
703 − 582 seconds. Spending three ticks then saves 1170
seconds. Thus one can improve all three coordinates even
with no available margin at this starting point. Convert to
μG by dividing the net ticks by 1048576. Subtracting rounded
upper bounds on spends is unsafe for pricing buys.

If three ticks are available, also retain S20 alone for speed.
Against the **624** baseline the same B345 + S20 destination
instead spends 10334 ticks, saves 1752 seconds and saves
264134 bytes after adding the 4096 byte interpreter allowance.
Indeed (5294647 − 5284316) + 3 = 10334. The difference is
precisely the starting sweep choice. Never credit the 287
tightening against 624 unless the 287 debit is included too.
Likewise no gain from keeping the split is available twice.
Do not combine these estimates with overlapping source
compression without repricing the retained files.
