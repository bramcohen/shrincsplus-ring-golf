# Low bill resource estimates from the selected case list

Run `python3 -I -B docs/reduction/scripts/LowBillDimensions2752.py`
from a checkout containing main 9b5586cc3, source 16e20263b and
history 5efba78c4. SHA256 of the report is
`b68496c3eb85a79fe42b146835d724b245b4badb292136b52efc39ff99aa7e8d`.
This uses Git file lengths and the digits of the selected plan.
All timings, peak sizes and closure sizes still require the build
queue. These estimates are for setting up those measurements.

## Source exposure

Here are the sizes in bytes of disjoint filename families, with
the exact prefix filters in [the script](scripts/LowBillDimensions2752.py).

| Family | Lean files | Bytes |
|---|---:|---:|
| Late | 947 | 16166385 |
| Low balance and fold | 5 | 11451 |
| Retain and walk guard | 248 | 1451555 |
| Source | 128 | 366819 |
| Interior | 638 | 22288932 |
| Additional history and physical source | 52 | 244119 |
| Total | 2018 | 40529261 |

This scenario includes unused checks and omits files outside the
filters. It measures neither an exclusive dependency size nor a
lower bound. If every listed file were needed the excess over
32 MiB would already be 6974829 bytes. The first target for a
queue dependency inventory is the 16177836 bytes of late and fold
candidates. Count each reached path once, assigning overlap to the
shared account and reporting late-only and fold-only separately.
For the 1 MB source allocation the measured Source family alone
leaves 633181 decimal bytes, before any other charged paths.
The 1.6 MB estimate in [Joint closure](InteriorJointClosure2752.md)
§4.3 covers new shared data and soundness code only.

## Price evaluation

Read the two base-six words for each pair in
[Plan](../../src/Uniform2752InteriorBandPlan.lean), process false
then true, dates in increasing order starting at 1 or 5−k, and
the caps in order. Pack at most 100 consecutive cases per shard,
without crossing a pair boundary. This gives 9704 cases in 138
shards. The next figures count dense positions before zero pruning.

At block b the incoming widths are 29,8,5,…,5, with final width 5.
The flag counts are 1,2,4,8,…,8,4. Multiply flags by incoming and
outgoing widths for one operator per flag. Count one plain operator,
then a free and a forced operator at every slot in the local window
(j,j+6] or (j,j+2] on triples. A zero arrival price can omit the
forced operator. These are the stored positions.

For visits by [flagStep](../../src/Uniform2752InteriorBandValue.lean)
scan backwards, adding another plain advance for each pending change.
Each local key occurs in a single block. Therefore the number of
pending keys increases by at most the number of local changes until
the first block consumes all keys. Count all thirteen mixing weights
per incoming row at that block. The dense model gives

| Cases | Stored | Visited | Mix |
|---|---:|---:|---:|
| All | 32307992 | 42648496 | 4041635 |
| First 100 at k=0, q=21 | 393568 | 556432 | 38376 |

advRow uses nine coefficient products per visited entry with new
shared. mixRow uses two per alternative. This gives 391919734
products. Excluding matrix generation, even the entire ten hours
would give the dense model about 91.86 µs per product. As one
sensitivity test reserve 1800 seconds for retain and 3000 for
the isolated late work of [LateDirectRateCache](LateDirectRateCache.md).
The remaining 31200 seconds would require 12562 products per second
if no other work were charged. Actual sparsity, reduction sharing,
generation of the 208 sieve samples and other root dependencies can
change the estimate substantially. The isolated late module times
are elapsed times, not a kernel measurement.

## Memory

Price a dense stored entry as six coefficients and a mix position
as one. At a scenario cost of 128 bytes per coefficient the largest
shard is the first hundred cases of (0,17) at 314376832 bytes,
about 300 MiB. This would permit a factor of about 82 over the
scenario payload within 24 GiB before other costs. Neither the
128 bytes nor that factor is an allocator bound. At 256 bytes
per coefficient the payload doubles. The largest visit count
is 581400 at (0,16) offset zero and the most mix positions are
45552 at (0,15) offset 100. Test all three in addition to the
(0,21) pilot, which is largest by total cases per pair. Capture
peak usage across every final module, including elaboration of
shared tables and cached dependencies. Earlier isolated late work
peaked at 6112 MiB and the SourceLean2752 synthetic probes have
individual sub-1 GB samples. Neither constrains an untested shard.
