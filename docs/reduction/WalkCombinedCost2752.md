# WalkCombinedAge against G4.2

Use ResourceLedger2752 at 66f860d7e, group G4.2. Its targets
are 786432 bytes, 1100 seconds and 10 GiB per process.
[WalkCombinedAge](WalkCombinedAge2752.md) with (5,5,3,2)
**fails the time model**. Its 544-second rank estimate excludes
the main terminal work. Keep it as an exclusive trade under
investigation. The following is a planning scenario for a
positive packed evaluator. The timings are not measured checks
or lower bounds on all possible algorithms.

## Source and peak

Use the ledger's 54 WalkGuard and 128 Source files. Their
156956+366819 bytes plus 190000 change allowance give 713775,
leaving 72657 bytes for assembly, comparison and any new
support. Allow 60000 for this last work, giving **773775**.
The 190000 covers the four changes in WalkCombinedAge and
assumes the code it replaces can be reused or exchanged at
equal size. The filename inventory includes some direct
modules and may omit required files. This is a conditional
source fit with only 12657 bytes left.

Use the ledger's 7.306 GiB high sample as a base scenario.
For a shard of 65536 products allow 12 KiB live payload per
product (four 24576-bit words), three times that space including
overhead and copies. This adds 2.25 GiB for a **9.556 GiB**
scenario. To see the sensitivity, output tags at c=28 give
1+3+4+26=34 entries per bit for t=3. At 352 bits per digit
the 68 digits fit in 23936 bits. At 512 bits they do not
fit in 24576. At t=5 there are 40 entries per bit. The
assumed sizes are neither a no-carry proof nor an RSS limit.
Larger products including the hot convolutions need smaller
shards in inverse proportion. The peak fit is unverified.

## Time scenario

    python3 -I -B docs/reduction/scripts/WalkCombinedCost2752.py

SHA-256 of stdout including LF is
`0ecf0382c69d577fe6e8dc8aef12782fd78238741158c8fbe8bec860d7acb9a4`.
Use 30 μs for a scalar-times-vector or similar packed
operation, in the spirit of SourceRankEnvelope2752, and
5 μs for scalar work. Use two passes as in LowBillTrades.
These prices assume efficient indexing. They do not include
a slow list lookup per coefficient.

| component | sites | μs per site | seconds twice |
|---|---:|---:|---:|
| prescribed | 31350564 | 5 | 313.51 |
| freshRow | 1007952 | 90 | 181.43 |
| freshScatter | 26278880 | 5 | 262.79 |
| mass | 5218260 | 10 | 104.37 |
| admit | 131901850 | 5 | 1319.02 |
| rank | 9072346 | 30 | 544.34 |
| panels | 5219294 | 540 | 5636.84 |
| fees | 34013714 | 5 | 340.14 |
| hot | 256504 | 500 | 256.50 |
| join | 62725611 | 30 | 3763.54 |
| terminalState | 2536536 | 10 | 50.73 |
| terminalDot | 142128436 | 30 | 8527.71 |

Total **21300.90246 seconds** for these loops. The other
two profiles 4,4,3 and 5,5,5 give 20562.72320 and
31677.48786 seconds. For a whole-case sensitivity scenario
add 156.10 seconds for existing sampled work on 3 of the
182 files, 179 seconds at an optimistic one second on each
remaining file, 200 seconds for new symbolic work and guards,
and 23 times 20 seconds for additional numerical setup
(prefix certificate, ranks, ticket construction, moments and
rounding checks, allowing four seconds per family per load).
This gives **22296.00246 seconds** for 5,5,3,2. The setup
allowance is a guess. Even assigning it all zero leaves the
model far over target. At ten times the loop speed and zero
setup the loops still take over 2100 seconds.

## Count derivation

Set d=q−k−x. A fixed state can admit one split for every
e+l≤min(5,d), then one slot per larger total through d.
Thus take R(d)=choose(min(5,d)+2,2)+max(0,d−5).
The counts deliberately include structural zeros.

* Prescribed masses use bit tags and raw ages with y+z≤d,
  at seven dates and three widths. Fresh admissions through
  six aggregate z and its bit into one word for each
  k,x,y,tx,ty. Charge 90 μs per word for a fast shared
  scenario motivated by SourceUniformStart2752 at 16e20263b.
  Scatter R(d) slots per word. There are three fresh passes
  at one and a common pass at each of two through six.
* Ordinary admissions use the two modes on those five
  common passes and the stored counts of WalkAgeCaps.
  Charge one mass visit and R(d) scalar sites per key.
  The rank row follows [WalkProjectedPanels](WalkProjectedPanels2752.md).
* For [WalkPanelCounts](WalkPanelCounts2752.md) cutoff seven,
  fix c, panel, s, p, late lane. Write n=q−c and let m be
  the minimum degree. There are n−m−p+1 choices of D and
  choose(n−m−p+2,2) choices of D,l. Charge per D sixteen
  packed mask products and two transforms as in
  [WalkPriceFold](WalkPriceFold2752.md) using **full degree**
  here. Also charge a scalar per fee. This assumes the sixteen
  left words are available from setup. No clipped price
  approximation is included. Charge eight large products at
  500 μs each per panel and s for [WalkHotProducts](WalkHotProducts2752.md).
* Each panel and s can supply up to R(c) targets per mode
  at fixed c. Charge a scalar times cold vector at each
  hot x and tag. Include both bit and projected tags, times
  three modes for a dense overcount. The terminal evaluation
  uses two projected state families and one raw bit family,
  with R(d) slots and two cold dot products each. The direct
  start at seven retains its raw ages.

## Comparison

Relative to the **64453-second dense rank-only** Walk row
the new rank model takes 544.34 seconds. Comparing the new
whole-case estimate to the old rank-only estimate gives
42157 seconds of difference after rounding. That is not
a like-for-like total saving. G4.2 has only 1100 seconds,
and the new rank work alone would leave 555.66. Profiles
cannot be selected on the rank delta alone. The dominant
remaining costs are terminal dot products, panel generation
and joining. These estimates should be replaced by measurements
if an implementation is selected after review.
