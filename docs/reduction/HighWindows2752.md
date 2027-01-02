# Bounding the checked windows in PairedHigh

## Evidence and estimate

The historical Linux measurements in LinuxMemory2752 list Step9 at
37.976 GiB and StepU64 at 26.119 GiB. The current bundle uses scalar
checks. Those historical peaks cannot be attributed to the new code.
The RT-04 pilot in #554 measured Alias29PortPairNew at 10.650 GiB,
below the 11 GiB threshold. The Shape4 figure of 11.67 GiB there
is from macOS. I found no matched over-limit Linux run for the
current versions of those suppliers. The pilot here targets the
two historical High outliers and leaves the already replaced Check
clients alone.

The split targets per-decision work. It has no guaranteed effect
on process peak. I estimate an increase of 12,000 to 20,000 bytes
of source on the scalar branch. Splitting can rebuild the same
claims more often. Measure time as well as memory before integration.

## Worked partition

Use the same true-window implication as LinuxMemory2752. For an
index i < a+b there are two cases. If i < a the left certificate
gives the decision at lo+i. Otherwise i−a < b and the right
certificate gives it at (lo+a)+(i−a) = lo+i. These cover the
empty cases as well. List.all_eq_true gives the result at all
indices without evaluating the parent range again.

Across the two files and three columns the original windows have
lengths 6,6,6,6,9,9,14,18. Keep the first four and partition the
last four into (5,4), (5,4), (5,5,4), (6,6,6). Thus the total
per column remains 74, or 444 positions across the six columns.
These are exact counts from the literal endpoints. The number of
kernel decisions rises from 48 to 84. The maximum length falls
from 18 to 6. Use separate theorem declarations for the shorter
checks. Keep all 48 original conclusions, by joining the shorter
certificates where necessary. On the scalar branch use the existing
runHit_of_scalarRunHit bridge at each leaf. This needs no claim
about the memory behavior of the evaluator.

## Validation still required

Measure both modules with matching inputs and build flags on Linux
and compare their maximum process RSS with 11 GiB. Check the packed
replay separately. A file boundary cannot ensure the comparator drops
the state of an earlier declaration. Neither the new peaks nor the
time cost are known yet.

## Source checks

I compared all 48 public theorem headers byte for byte. Enumerating
each leaf interval yielded each of the 444 (module,column,index)
triples once. In the scalar version the outer range and the scalar
range agreed in every leaf. Measured increases from file byte counts
are 7,874 on main and 10,832 on the bundle. I kept the join local
to each module to avoid invalidating other users of the batch code.

The main revision c236f8d965 lacks the existing
Uniform2754PairedHighRun import. Its two-root plan therefore cannot
check the closure. The scalar version on a9115b5168 retains its
imports. A local dependency plan using the corresponding assembled
sources resolved 1,682 modules. No Lean build or RSS measurement
is implied by that count.
