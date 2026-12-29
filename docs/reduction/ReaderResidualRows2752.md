# Physical reader rows at 2,752

## Approach

[ReaderMixture §3](ReaderMixture2752.md) first averages the selector
and options and then exchanges free assignments. To carry out that
order, keep the raw coefficient table, key, coins and the part of the
physical table left after removing message rows and salt starts.
A projected leaf need only represent this residual experiment.

## Estimate

This is an exact identity of finite laws. There are 92 fresh bits per
message in the starts table. Each seed word contributes its other 164
bits to the residual experiment. Each message and salt together give
one fresh 256-bit word. For m messages, s salts and d coordinates the
three bit counts are

    residual      256(d − m − ms) + 164m
    starts        92m
    message rows  256ms.

They add to 256d. This counts all the overwritten coefficient positions
among the original coordinates when they lie outside the two fresh
families. Their original words can be drawn and later discarded.

## Proof

Fix key and raw table. Assume the domain contains disjoint injections
for the message rows and the salt seeds. Split the coordinates along
the image of their disjoint union and its complement. The complement
has cardinality d − m − ms and may be numbered separately for each
key. On each seed word x, division by 2^92 gives the 164-bit quotient
and the starting salt given by the remainder. Combining by multiplication
and addition inverts this split since x is below 2^256. On the message
rows use the usual bijection between words and their value indices.

The resulting bijection sends the uniform original table to a product
of uniforms, also when the numbering depends on the fixed key and raw
table. Swap the independent player coins ahead of the table draw. Read
the installed sample by recombining the three pieces and installing at
the coefficient addresses. This reproduces the reader draw for all
tests on that sample.

Take an indicator for a particular sample. On active leaves sum over
the selector and decoded options. The selector marginal and the decoded
row law give the full independent rows. On inactive leaves use the same
uniform rows directly. Sum over leaves with their original probabilities.
The residual representation then gives the reader draw, including coins
and the original key. Finally restrict to any fixed key. Only that key
can have positive mass at the chosen sample. Its uniform probability is
positive and finite, hence cancels between the two descriptions. This
is the installed input of the [two-base transfer](ReaderTwoBases2752.md).

The representation of the residual exterior and the count of the two
branches in the completed population remain separate hypotheses. Neither
is a claim of independence conditional on an individual selector.
