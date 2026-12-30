# Capped rows, second review

I checked ReaderCappedRowsProof2752 at 6199b612aa against the reviews
30e89b9146 and 5c3aae85ca. The revision changes only the paper from
b4dd521920. I reran the unchanged Python companion on that base. All
five suites passed, including reconstruction of the capped image
eb9d8170… from 955d7e95…. The verdicts below concern the paper proof.

## R1 passes

The caller supplies the count banks and hot data. Only the current digit
and position need agree after quotient projection. The HT loads use
shifts 19, 28 and 37. The paired load and shift, and link load and
return, let the temporary registers differ between cuts. At a hash cut
the live data determine the same input. Agreement on the intersection
of the two runs' queries now suffices for the reply, without assuming
the two query sets agree in advance.

The quarter selection can change the PC trace. Exactly one match executes
the three stores, preserving the 243 count. The mark bytes at offsets
24 through 47 are dead for this comparison. The owner is compared at
call boundaries. The frame argument separates the output cursor, stop
and completion flag, including initialization before first consumption.

## R2 passes

The four phases distinguish a returned value from a committed record.
With j committed and b indicating the pending side, the waiting counts
are (j+b,j) and the returned counts are (j+1,j+b). The pending output
has consumed one more entry than it has committed. This covers the
first return with CUR still zero. Credit is measured before the debit
at t and after it at t+1.

The scan compares the partner at offset 20 and advances by 48. At most
255 unequal predecessors leave at least one unit of the scan counter.
The append keeps the pointer and link cell distinct. The induction
therefore reaches the prescribed width without an early Full under the
stated bucket bound.

## R3 passes

The stopped prefix includes the duplicate-producing request. Fixing r
fresh answers costs exactly the inverse r-th power of the answer-space
size. The full product supplies the bucket count before applying
any_short_le. The callback cuts preserve the accounting through the
debit, including acceptance on the final credit and the stop at the
fourteenth refusal.

## Capped interface passes

Use the capped submission throughout, including the initial state,
visit, stages, request comparison and actual cover. I checked the
target definitions at 1554cf5e30 and the capped interface at 33de913e3.
For fixed state and covered domain the target common set is contained
in the capped common set. Each target row lies in the union of the
capped common set and its corresponding capped row. A KeyWord takes
the first alternative. Otherwise the identical address projection
and rank test give the second.

Every locality field loc3, loc2 and loc1 already includes the common
set. Taking unions therefore gives the needed inclusions even when a
row loses key coordinates. Applying liftD_mono then within_mono keeps
the same table and computation. The success and carry equalities are
independent of the regions. The enlarged common set requires the
capped noMsgC, and the capped noMsgR supplies the row exclusion.
This verifies the transfer for the stated capped instantiation.
