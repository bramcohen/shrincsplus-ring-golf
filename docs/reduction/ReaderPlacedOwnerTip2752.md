# Owner records needed by the placed reader

## Approach and estimate

ReaderPhysicalPointers2752 needs the index of the original table read
and its value at the final state. The existing retained record gives
the earlier root query. Carry two more facts from the same read,
without adding another execution. Estimated extra execution cost is
zero. The project build cost is unmeasured.

The following constants are measured from SignLogOwnerRows2752,
SignOwnerFrameRows and ReaderPhysicalWidths2752. In height order
four, five, six the leaf capacities are 616, 274, 211. The latter
two yield table prefixes of 548 and 422 bytes by multiplying by two.
The uniform bound 616 from Bounds.capacity is insufficient for those
short prefixes.

## Interval bound

At allocation the capacity lists are the common prefix
[0, 12250, 2640, 1250] followed by [616], [162, 274] or
[162, 77, 211]. Strip the common prefix from Nodes and take the
final level. For the three heights its starting indices are 16, 32
and 64, respectively. For any leaf j write j = count + r with
r < count. Apply frameInterval to that final level and r. The upper
address check uses the same rowEnd recurrence as allocation. It gives

    limitAt s j = beginAt s j + 32 * tipLimit h.

The measured multiplier 32 is the entry size in frameInterval.
Extend Spacing with this equality. Its existing transport preserves
both endpoints. At insertion Bounds.count says that endAt is the
same start plus 32 times the existing count. AtTip.room is strict,
so the old count is strictly below the leaf capacity. It is the
index recorded in the birth certificate.

## Persistence of the table bytes

The high region starts at 0xff6000 as measured in Stores.Menu.High.
For each cache growth, take the old history from Origins and advance
that same history through the growth. Both copies agree with the
same initial state on this region by KeptCopy.inputs. Transitivity
therefore gives equality of the two current states there. Store
that fact at birth and compose it at each ledger remap. In the tip
read proof, extract it from the same ledger witness as the index
bound. The old read statement follows by forgetting the two extra
conjuncts. The half-slot caller uses the stronger statement, so
commonHalf transfers the table byte at its actual index.

For the mixed owner proof, KeptCopy.labels gives the corresponding
label comparison by restricting to the label lanes. The address
bounds are exactly those proved by SameLabels.move. Apply that
lemma with the identity copy on the left and the history copy on
the right. No additional label premise is needed.
