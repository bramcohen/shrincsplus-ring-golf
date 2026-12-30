# Recovering exact block masks from physical meetings

Fix a four-turn block with first site at s and a helper label.
If it meets the target at any local site 0 through 4, let a be
the least such site. The label enters at a=0 or arrives on turn
a−1. There is only one visit interval. To see this, use Close
from Alias29Contacts at the meeting with radius zero. Each step
doubles the radius and adds one. Before any subsequent step in
the block the radius is at most seven. Thus closeNotFar excludes
a distinct parent of the same child by aliasFar. At a common
parent the same child is equivalent to matching directions by
stepChoice. Consequently at i≥a the two sites agree at i+1 iff
they agree at i and the direction bits agree.

Let D be the first differing bit from a, or four if none. On the
five sites the helper is central exactly on a≤i≤D. This follows
by the preceding recurrence, with the four-bit first difference
applied to the xor word. At a central turn i, the direction matches
iff i<D. Hence at each turn the implication in centralMiss for this
label is precisely membership in Words.missed. The rank comparison
uses the block index from splitRanks since (4z+i)/4=z and the
digit coordinate is i. A label with no meetings imposes no test.
Site four membership is exactly D=4, including an arrival at four.

Enumerate the participating labels by any bijection. Taking the
intersection of their individual masks now gives the exact physical
centralMiss mask. Summing the live indicators counts the actual
outgoing labels. Replacing each draw by an arbitrary completion on
the read interval changes neither result by stop_eq. Both statements
hold for the same draws, so no extra factor for an independently
chosen mask or survivor count is needed.
