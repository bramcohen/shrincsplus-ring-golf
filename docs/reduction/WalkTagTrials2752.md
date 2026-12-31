# Which Walk tags can be joined

Use the corrected RefinedGate in [WalkBill](Uniform2754WorkerThreeWalkBill2752.md)
and its terms after applying the 6/5 envelope and hot cap one
from 16e20263b. Keep prescribed masses (including the direct
start) in their own computation until they enter the ordinary
transition. Sum masses on projected keys. There are no maxima
over incoming weights in this projection.

## Exact special case and counterexample

The count-one equivalence between tags 2 and 3 is **false**
at a hot terminal position. In [WalkFees](scripts/Uniform2754WorkerThreeWalkFees.py)
the quiet coefficient at U¹V⁰ with x=1 is 4 for tag 2 and
2 for tag 3. The former can choose a four, whereas the latter
can only choose an eight which loses its U term, or the
ordinary two. The loud coefficient 8 is common. A subsequent
cap on the late index cannot identify these two quiet terms.

For a count-one cold position, however, both admission rows
begin with 4 and end immediately. In the terminal maximum
tag 2 permits an extra flag giving 4 in place of 8. Replace
that flag by the eight flag at the same position. This preserves
the number of flags in that age, hence both clipped counts,
all budget tests and the other factors. The y factor changes
from 1+4U+4V to 1+8U+8V. The z factor changes from 1+U+4V
to 1+U+8V. Both changes are nondecreasing coefficientwise.
Since the flag options for tag 3 are included among those for
tag 2, the coefficient maxima are equal. Omitting z entirely
also respects this equality.

At a nonterminal position x is carried unchanged to y, y goes
to z with unchanged or smaller count, and z disappears. At
zero count the tag resets. The new x tag comes from the rank,
independently of the old tags once admissions are fixed.
Consequently for the first five outputs one can identify
2 and 3 at any count-one position. For output six do this
only at y and z. Formally use backward induction on remaining
steps. At seven the terminal equalities above identify the
continuations. Earlier, the two states give equal admissions,
and each common rank term maps them to states equivalent under
the next relation. This proves equality of the exact linear
value. Reassociating upward machine additions can still alter
a replay ceiling.

## Upper projections

For the numerical trials consider the following more aggressive
maps. Every zero count keeps tag zero. At any positive count
one always maps 3 to 2 if the count is one, **including** hot.
For counts at least h apply the indicated additional map.

| policy | old 0 | old 1 | old 2 | old 3 |
|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 2 | 3 |
| 1 | 0 | 1 | 2 | 2 |
| 2 | 0 | 2 | 2 | 2 |
| 3 | 1 | 1 | 2 | 2 |
| 4 | 2 | 2 | 2 | 2 |

Order the tags by inclusion of available flags, thus 0 below
1 and 3, both below 2. Every replacement is upward. The badge
rows 11,21,42,41 for tags 0,1,2,3 respectively are ordered
componentwise along these edges. Therefore both inputs of
every linear admission factor increase weakly, including the
early input at y which is zero except at badge 4. At the final
stage every permitted choice of flags remains available with
unchanged counts and clipping, for the quiet and loud maxima
separately. The old and new states can use the same rank term
and post-step counts. Carried tags remain ordered even on a
reset to zero at both states. Applying the new projection
at the destination only increases the upper tag. Backward
induction therefore gives a pointwise upper continuation at
every projected key. This uses identical counts in the relation.
No monotonicity in a count or in the numeric tag code is needed.

## Sizes

    python3 -I -B docs/reduction/scripts/WalkTagCounts2752.py

For each x,y,z with sum at most q multiply the three image
sizes and q+1−x−y−z possible k values. Sum over loads 6..28
and six outputs per mode, with no sparse elimination. In the
counter the line 0 denotes the exact exception above, **not**
numerical policy 0. The second and third columns below count
all six outputs and the q=28 first output respectively.

| projection | six outputs | q=28 first |
|---|---:|---:|
| unchanged | 62889084 | 1700357 |
| exact | 56145208 | 1538220 |
| 1 at 1 | 27736344 | 743618 |
| 2 or 3 at 1 | 8957304 | 236321 |
| 4 at 1 | 1422504 | 35960 |
| 4 at 3 | 5698710 | 122178 |
| 4 at 5 | 13825602 | 283989 |

SHA-256 of the count output with LF is
`c0006bec3c2530319ea39ad52a48cd82d760df2924f8043c8ee4d8368de6f191`.
These are bounds on key counts. They exclude start keys and
do not count fan-out or price construction.

## Initial price check

Use the same tree as [WalkFrontPools](WalkFrontPools2752.md)
at 16e20263b. Keep the original front panels in this test.

    python3 -I -B docs/reduction/scripts/WalkTagTrials2752.py "$tree/docs/reduction/scripts" 12 0,1 1,1 2,1 3,1 4,1 4,3 4,5

The run used the cached input for this load. SHA-256 of the
seven reporting lines beginning with 12, including LF, is
`e9d532c99fbc0407ae918c6fac6d289b244eb2ab31c74414e4e354814fb96963`.

| policy | h | three widths in billionths of one μG | excess over installed |
|---:|---:|---:|---:|
| 0 | 1 | 600062599 | 453430 |
| 1 | 1 | 662861137 | 63251968 |
| 2 | 1 | 729154563 | 129545394 |
| 3 | 1 | 1055066217 | 455457048 |
| 4 | 1 | 4838583423 | 4238974254 |
| 4 | 3 | 620284966 | 20675797 |
| 4 | 5 | 600157552 | 548383 |

Against 599884388 before projection, even policy 0 increases
the load by 178211. Policy 4 at 3 has a smaller key count
and lower price here than policies 1 through 3 at 1. A
trade decision requires larger loads and the full cost model.
No aggregate or checking claim follows from this single load.
