# HT3 parent headers from level intervals

Keep the statement of SignLogRetainedTopBands2752.topBands in the A5
namespace. Fix a profile K and m < topCount K. Put d = topCount K − m,
L = topLow K / 2^(m+2), U = topHigh K / 2^(m+2) using floor division.
The valid j form [L,U]. For profiles 0 and 1 the successive intervals are

    [128,205] [64,102] [32,51] [16,25] [8,12] [4,6] [2,3]

For profiles 2 and 3 they are

    [103,127] [51,63] [25,31] [12,15] [6,7] [3,3]

A finite certificate over K and m alone establishes

* 2^d ≤ L ≤ U < 2^(d+1) and U < 412,
* d + (shallow K 3 + 1 + m) = 8,
* Frames.modulus L = topPathMod K m,
* U < c or c ≤ L for each cutoff c in 2,4,8,16,32,64,103,128,206,256.

For any L ≤ j ≤ U, j < c iff L < c at every cutoff. Substitution
through Uniform2752.Top.row gives equality of the entire rows. Both
arguments lie below 412, so Frames.modulus takes the row branch in
both cases. This proves the required modulus equality.

Also log2 j = d. The unsigned differences j − 2^d and 8 − d have
nonnegative operands in order and fit in 64 bits. Hence the two machine
differences w j − origin j and level j are the words of j − 2^d and
shallow K 3 + 1 + m respectively. Addition of words distributes over
conversion from naturals. The internal header has its two shifted fields
at 16 and 28 and constant 0x3200 = treeKind 3 on the right. Commuting
this constant to the left and reassociating gives exactly parentHeader K m
(j − 2^d).

This changes the size of the finite enumeration. Previously the four
profiles examined 2·411 + 2·252 = 1326 values of j including 418 in
range. The new certificate covers 26 nonempty intervals and uses a
uniform implication for each member. These are counts of cases, with
kernel time and memory still to be measured by the queue.
