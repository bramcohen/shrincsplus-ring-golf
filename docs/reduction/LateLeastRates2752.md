# Direct bank substitution on RT-14b

This completes the rate input of [LateLeastReplay2752](LateLeastReplay2752.md).
Run python3 -I -B docs/reduction/scripts/LateLeastRates2752.py
with the historical producer's C++ and GMP dependencies. The SHA-256
of stdout excluding compiler diagnostics is
32ae5b062f1629876f362bc1ff1541d30e66ed2332d78209e70e9b376c4ae74d.

## Construction

The old producer requires a literal alphabet. For each of the four
RT-14b alphabet runs enumerate the allowed triples in order and
complete the fourth coordinate by subtraction. Repeat the resulting
16-bit entry by its three-bit multiplicity. Compare the concatenation
to the historical literal at 1a72f82bd73ed78793bd58ca454b82a85abbea00.
All four agree. Give both historical readers the same literal in a
temporary tree. Keep the historical producer's source digest checks.

Generate the integer rows before rounding. For family nine use the
output-true rows of family five, send t=2 to true and t=0,1 to false,
doubling only t=1. Check this identity against the independent fourth
terminal calculation before using it. Pool by multiplying each split
by choose(e+l,e) and summing at fixed k,e+l,input,output,s. On fine
nonterminal rows merge the positive tags. At the terminal retain
total degree through eight and merge output flags only for pool.
Round the resulting positive entries upwards to twelve significant
bits, then lay out by family and lexicographically sorted input key,
with sorted header positions within a key and ascending s within
each header. Verify all absent rows too.

| Table | Equal 28-bit headers | Equal 21-bit body digits |
|---|---:|---:|
| Fine | 39512 | 37897 |
| Pool | 15660 | 114278 |

## Consequence for the route

For each legal slice the header gives the same starting index, length
and offset. Hence every returned coefficient agrees, including zero
outside the slice. Substitution into the charge and frame experiments
leaves all arguments unchanged. The same bank is available at the
low callers without a comparison proof between different rounded
rates. This test covers the historical polynomial generator. A Lean
generator taking the maxima of checker demands as in LateLeastFrame2752
may emit different digits or row ordering. Compare at the lookup
interface in that case and run the original checks on the new bank.

The temporary producer is only an experiment. The venue source would
still need its own generation and checking path. There is no change
to the packed estimates or μG prices in LateLeastPrice2752. No Lean
or venue run is claimed.
