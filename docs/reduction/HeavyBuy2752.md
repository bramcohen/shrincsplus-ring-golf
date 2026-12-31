# Buying heavy margin with extra sweep cuts

Base is the tight split with 624 brackets and endpoints 13 and
20 both retained at the special cell. Use ticks of 2⁻²⁰ μG.
These alternatives modify only loads 46–49, so they are compatible
with an independently repriced special cell at load 29. Positive
resource numbers below mean additional work.

| Flag | Direction | Change to sweep | Ticks recovered | μG recovered | Added B | Added s |
|---|---|---|---:|---:|---:|---:|
| B4one | buy | add 4 at width 32 load 46 only | 141788 | 0.1352195739 | 1024 | 3 |
| B4eight | buy | add 4 at widths 16 and 32, loads 46–49 | 270817 | 0.2582712173 | 1024 | 17 |
| B4all | buy | add 4 at all three widths, loads 46–49 | 271522 | 0.2589435577 | 1024 | 26 |
| B6all | buy | add 6 on those twelve rows | 90133 | 0.0859575271 | 1024 | 26 |
| B10all | buy | add 10 on those twelve rows | 6777 | 0.0064630508 | 1024 | 26 |
| B4610 | buy | add all three on those twelve rows | 368436 | 0.3513679504 | 2048 | 76 |

Use one flag only. Estimated extra source assumes a branch on width
and load in the common interpreter with no stored extra table.
For a additions use ceil(4a·9900/19000) seconds with two passes.
Do not credit these against S. In a design without the interpreter
add its 4096 B once when needed.

## Proof and reproduction

Use the exit partition of HeavyTrades §3.1.3. An insertion at 4
replaces (3,5] by (3,4] and (4,5]. The other two split (5,8]
and (8,13]. On each event the new upper endpoint still dominates
the actual exit count. The final two permanent blocks, initial
correction and spill are unchanged. Subtract a rounded lower
evaluation at the predecessor from the rounded upper evaluation
at the new endpoint, both under the new endpoint's tariff.
Then weight and round the entire row up. Compute the difference
of integer row ceilings, including unchanged terms, before summing.
The individual insertions are not assumed additive.

Run python3 -I -B docs/reduction/scripts/HeavyBuy2752.py.
The twelve lines are width, load, old price and four tick savings
for 4, 6, 10 and all three. SHA256 with LF is
a16e1dc53c61b0914cab2be0824c581493bb19da08be5769f4892aecea85371c.

## Combination that improves all three estimates

The H287 mask on width 32 load 46 is 0xbf, omitting only 20
from the original sweep. It leaves the entire (3,5] term intact.
If the unrounded reduction is r, any observed difference of upward
ceilings is either floor r or ceil r. Thus on a different unchanged
background with the same local term the saving is at least the old
integer saving minus one. Apply this per changed row only where
the neighboring endpoints are preserved. At B4one credit 141787
ticks against H287. This proof does not license B4one on a mask
missing 3 or 5.

| Flag | Direction | Price change in ticks | B saved | s saved |
|---|---|---:|---:|---:|
| Special endpoint 20 | spend | 3 | 268230 | 1170 |
| H287 | spend | 50810 | −4096 | 703 |
| B4one on H287 | buy | −141787 | −1024 | −3 |
| Combined vs tight 624 | buy | −90974 | 263110 | 1870 |

The combined improvement is at least 0.08675956 μG. A second
choice, H287 with B4eight and the same deletion, recovers at least
270817−8−50810−3 = 219996 ticks and saves 1856 s and 263110 B.
All eight masks are 0xbf. No global margin transfer is needed.
The estimates require that the deleted rates have no other user
and that the common interpreter and directed prices are certified.
