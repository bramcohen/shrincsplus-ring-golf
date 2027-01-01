# Deductions and sink products

In [RetainedContact §§4–5](RetainedContact2752.md) let B=2048.
Use the existing labelBudget u s, which is L_s/(qB) at q>0.
For any fixed prefix let D be a finset of unavailable distinct
labels. Suppose the basic contributions on D vanish and those
outside D are bounded by labelBudget. Add |D|/B to the sum by
inserting a contribution 1/B at each excluded label. The pointwise
total is then bounded by labelBudget everywhere, giving the
deduction without division by q. Separate the exit contributions
before this operation, and keep all incoming prices unchanged.
Thus a full budget of p/B leaves at most (p−|D|)/B, with natural
subtraction safe even without a size hypothesis.

Index sinks by the disjoint sum of n guard indices and the pairs
(z,i) with i less than the number l_z of additional arrivals. An
equivalence onto the actual sink set is needed, since distinct
requests can share a position. The guard product is bounded by
(G/B)^n. In one block the i-th chronological additional sink is
bounded by (p−C−i)/B since |D|=C+i. Multiply the product by
(1/2)^l for the incoming bits. Induction adjoining the last i
gives (p−C)_l / 4096^l, exactly Block.rate. No incoming bit or
sink for the compulsory label is included. Multiply over the eleven
blocks and then by the guard bound, also for l=0 and n=0.
