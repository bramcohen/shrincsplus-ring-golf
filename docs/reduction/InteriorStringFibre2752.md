# Deterministic strings for a fixed physical trace

This gives the interface of Quoted in Uniform2752InteriorParamCheck
at 5efba78c4 with [the two late tags](InteriorTailMark2752.md).
The crucial point is that code is a function. One sorted description
cannot be split fractionally over all permutations of its dates.
Also the geometric layout in TokenSlice may need a fixed target path.
Both issues can be resolved before passing to StringLaw.

## Alphabet

Fix a supported trace u. Use the block choices of
[InteriorHistory](InteriorHistory2752.md) §1 with the following
conventions. Entering tokens are numbered in a deterministic order,
initially by label in the initial subset, thereafter by survivor
order, then new survivors ordered by date and position. Use a fixed
place for a compulsory arrival at its date. Store divergence within
this block or survival past it for each token. Store the actual mask
and the **sorted** dates of extras, including repetitions, retaining
the order of the labels at each date in the history records.
At a block carrying a change, use the operation specified by the
incoming change, not the identity of a subsequent label.

At F=j/4 store in addition the full target owner and 44-bit
target turn word τ, the near class (absent or an age), and the
resulting alternative, including immediate changes. The all-false
alternative distinguishes an arrival from a separate exit. Do not
put the target digit words, target terminal column or any helper
labels into this extra field. The total number of τ is u₀·2^44
where u₀=16·2^k. On a separate or compulsory alternative include
one factor 1/2 for the near witness turn in the first block even
if its physical date is later. It is then excluded from every
other local price.

Take finite alphabets of local strings compatible with the two
vertices of the fixed trace. The first alphabet only requires
compatibility with its own two vertices. In particular there can
be several near alternatives with the same vertex pair. Use as
fallback a string from a positive draw witnessing support, one
for each block. On positive members take the strings just read.
On other arguments of code use this fallback. Each descriptor
is now counted under exactly one string tuple. Given a tuple,
initial subset and guard offsets, the token numbering reconstructs
each run unambiguously by induction on blocks, without a factor
for relabeling. An inconsistent tuple has splitDraw zero.

## Local price and ties

For each fixed block string multiply its word probability (joint
over the one target and all token words), prescribed run-bit price,
and the ordinary root prices, omitting j and the freed slot.
Include the first class fee at F only, together with the indicator
of consistency of τ with that class and alternative, divided by
u₀·2^44, and the helper half above when needed. Multiply by

    ∏_{l=0}^{m−1} max(P(d_l)−c−l,0) / ((2·2048)^m ∏_d n_d!)

where d_l are the m sorted extra dates, n_d their multiplicities,
c the entering count and P(d) the corresponding slot arrival
price. With a compulsory arrival this still uses only the m
extras and their ranks. If the applicable law bounds P by a
larger common maximum the expression can only increase. In the
tail keep the exact mask probabilities through this definition.
All prices are nonnegative.

The sum over this alphabet has the required row bound as follows.
For fixed sorted dates, group **all** the remaining run and mask
choices, preserving the transition, admission bit and side. For
any unsorted date tuple in this orbit there is a unique stable
sorting permutation. Transport the run choices along that
permutation, leaving entering and compulsory tokens fixed. This
bijection preserves exit counts, all fair-bit factors and the
joint mask law by renaming independent digit coordinates. The
sorted ranks therefore have identical product. If an alphabet
was restricted by outside feasibility, first enlarge to every
local run choice by nonnegativity. The number of unsorted tuples
is m! divided by the product of n_d!, by successively choosing
the positions of each date. Thus summing with divisor m! over
unsorted tuples gives exactly the sorted contribution. This
conversion is made **only in the proof of the sum bound**. For
example two distinct dates have divisor one in the sorted
weight. Using two at the individual-code step loses a factor two.

Apply ordinaryRow, mandatoryRow or emptyRow at 5efba78c4 after
this conversion. These give the core coefficient bounds of
InteriorHistory §6, with side determined by the actual mask.
For tail rows group the two disjoint sides before using that
the probabilities sum to at most one. This gives the shared
total in Fits as well as the component inequalities. For the
first alphabet sum τ for each age before grouping changes.
The fraction of targets with first true oriented turn i is
2^(−i−1) since the corresponding i+1 coordinates are fixed
successively. The two all-false branches each have coefficient
2^(−z−2) at age z after the helper half. For the absent class
the target fraction is one. These are exactly wmix/128,
including local changes with no carried code. The endpoint
payment is [InteriorFrontMenu](InteriorFrontMenu2752.md).
Use the sum of these nonnegative alternatives for the raw
row weight and apply the block scaling only in PhysicalDate.
Equivalently define the StringLaw price as its weight sum by
reflexivity and use the calculation above as fit. No incoming
weight is conditioned on later reachability.

## Cancellation for Quoted.price

Fix the tuple, initial subset C of size c₀ and ordered guard offsets
o of length h. Apply [InteriorRecordPorts](InteriorRecordPorts2752.md)
at the fixed target τ. In TapePrice.intervals choose the token
injection of that record at every block. The injection is constant
for this record even on nonsupport draws, since each token's label
is read from the record or C. For the target owner and turns in
Columns take the indicator of equality to τ. Its mean is precisely
1/(u₀·2^44), independent of the target column. Consequently every
layout and transition probability may be constructed for this
single τ. Outside that event use the zero indicator.

For each helper in C the initial owner test has mean 1/u₀.
For a helper outside C use the complementary test with any
first fresh endpoint probability averaged over its permitted
owners. This gives (u₀−1)/u₀ times the fresh probability in
[prefix pricing](InteriorPrefixExit2752.md), with fresh probability
one if unused. Multiply by u₀^q to leave (u₀−1)^(q−c₀).
Subsequent endpoint intervals start at a specified point.
Their means go to the contact factors. Prescribed run bits
and extra joining turns go to their respective block weights.
Disjointness and the dummy-bit exchange at 45 are the interval
premises of HistoryProduct. The guard factor is independent
because no helper used for the added 45th bit supplies a tested
terminal column.

For final center count c*, Source.labels gives the injection of
centers and ordered outside labels. Source.actualScore gives score
one on the original event. Drop the remaining selection tests
before averaging columns. projectedCost in Uniform2752InteriorParamMean
then gives, with G the guard rate at the final flag,

    2^200 · orderedCount(c*,o) · G^h
      / (1020^(1+c*+h) · h! · 2048^h) = guardCost G c* o.

Here the h! comes from the ordered guard choice, G/2048 per site
from the matching budget and 2^200 from normalization. Keep the
column mean and factorial in common, and leave G^h/2048^h
inside the Model.total bound until combining the two. There is
no division by a potentially zero weight. Similarly each extra
factor of 1/2 comes from its joining turn, 1/n_d! from orderMass
and the price divided by 2048 from the site budget. All remaining
contact coefficients are precisely the root and label products
of TokenSlice.ofRecords. The first alternative is fixed for this
tuple, so use its near class's whole first payment, never one
payment per large set.

Thus taking cost = common · Model.total I b gives

    cost ≤ (u₀−1)^(q−c₀) · guardCost G c* o · ∏ i, weight_i(string_i).

For empty support one may use the same constructor with an empty
record set, zero common, empty site and root types, zero model
coefficients and denominator 2048. The cover follows from the
zero splitDraw, label fallback exists since q≥4 and every site
condition is vacuous. GuardStrings now sums the initial subsets
and offsets. No enumeration of target words in the numerical
certificate is needed. This argument is conditional on the
interval, selection, local geometric and matrix comparisons in
the census. It costs zero ticks. Estimate 12–25 kB beyond the
local certificates to group the sorted strings and expose the
target average.
