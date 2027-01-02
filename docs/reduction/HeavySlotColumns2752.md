# H2m from representative books to all live columns

Use a common unit guard price G, with the factor (G/2048)^N handled
outside the front tariff. For a fixed filtered set B and reference
assignment h, keep the front tag i, marker flag and actual settings.
The four cases of a common group are as follows.

| case | tag | marked | reference |
| --- | --- | --- | --- |
| normal without near | 0 | false | empty forced sets |
| normal near m | m+1 | true | empty forced sets |
| waived with key w | w.1+1 | false | empty forced sets |
| compulsory near m | m+1 | true | named singleton |

For every member of B keep the corresponding case predicate. Projection
along the first index of a successful row gives Modes, including the
reference restriction. Projection at any member gives the tag. When B
is nonempty the actual tariff in each case equals
(1/2)^marked times WordTariff.mass v i. In the normal positive case
the zero-prefix test is true. In the compulsory case the time agrees
as well. In the waived case the time and first-one tests both hold.
There is no need for this equality on empty groups because Columns
starts with a nonemptiness premise.

Take h satisfying Refers and the indicated reference restriction.
For each history with nonempty successful rows and realized trials,
rows_of_live gives the common row data. It suffices to furnish one
finite book, first date j, coefficient function c, height mass v i,
ordinary heights unitRate, and representative data of HeavySlotCharge.
The book and representative may depend on the history. Transport j
and c by equality before applying common_charge. This gives Tables.
Apply column_of_tables with the gate and the nonnegative tariff.

The base, waived and compulsory filters are subsets of liveSet.
Restrict each by filter membership, use the corresponding row of
the table, and apply the preceding implication. These are exactly
the three fields of NearArc.Costs. Numerical prices, the physical
book construction and the gate remain inputs.
