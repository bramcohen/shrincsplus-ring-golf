# The repeating lower header

Let D be the picked depth, B = 8, 9, 8 for HT0, HT1, HT2, and R
the route. Then B = D + shallow, including the short HT1 case.
Put j = m+2 for repeat m and d = D+1-j. The selected frame is

    W j = (2^(D+1) + R) / 2^j = 2^d + R / 2^j.

The route bound R < 2^(D+1) puts W j in [2^d,2^(d+1)).
Throughout this interval the two position registers equal
(word (2^d), word (B-d)). Check the base at the ten powers of two
up to 512, with d ≤ B. For the induction within the interval, the
next frame number is strictly less than twice the origin so the
doubling branch is not taken. All comparisons use values below 1024.

Thus subtracting the origin leaves R / 2^j. This is also the verifier
leaf index shifted once for the first merge, then m times, then once
for this parent. The level B-d is shallow + 1 + m. The remaining
constant header bits are treeKind by layer, so associativity and
commutativity of bitwise OR identify the complete first word.
The second word is treeNumber, obtained by shifting the packed
coordinate by 9, 19 or 28 bits.

At m the pair of inputs is pairs (m+1). The bit-mask argument of
SignLogRetainedOrder applies at any level below 64 and restores the
original order of the two packed cells after choosing and reading the
opposite cell. Substitute these facts into Archive.selectedParent
at j-1, then mergeFold, to obtain TreeMade on groups 1 through 3.
The level-zero input pair to the separate first merge still needs
the selected tip and the sibling label.
