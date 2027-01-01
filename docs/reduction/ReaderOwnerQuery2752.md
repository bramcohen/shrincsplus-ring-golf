# Owner query at the returned state

W21.176, NonceOwnerBank2752 at e616465ac. With the opens of
SignLogA5OfferPair2752 and offerFrame use

~~~lean
theorem query_after {s i : MachineState}
    (pair : Pair (regs s)) (snap : regs i = regs s)
    (fr : offerFrame s i) : query i = query s

theorem ReturnedOffer.queryEq {x : Paid} {s i : MachineState}
    (out : ReturnedOffer x s i) : query i = query s
~~~

The two low words at 4328 and 4320 are preserved by offerFrame.
For each of the other four operands, use the left or right snapshot
projection to identify the pointer. Entry gives the required lower
bound even at displacement zero and room for the addition of eight.
These addresses are outside all exclusions of Away and differ from
0x2008. All remaining words vanish. Rewrite query by the resulting
function equality. For the actual returned receipt use AtSelection
with the two occupied entries of Roots and the snapshot and frame of
ChosenOffer.done. The same argument applies on the right of Roots
by its two register equalities.
