# Low saved comparisons at the two reached receipts

W21.175 at 54bb5935b, NonceLowMarks2752. Preserve the OrdinaryRows
given to pairReceipts from firstSeeksWithRows in the success branch
of TracedOffer. Pass that witness through paidAtTop and producePaid.
Use the rule

~~~lean
def paidReceipt : ReceiptRule := fun _ _ _ l => PaidKept l.x ∧ OrdinaryRows l.x l.a
~~~

This restricts the table to the very receipts supplied by the producer.
The unqualified tracedAtTop still follows by projection. On either
side of paidComparisons use lowSaved on the corresponding rows with
Held.left. For each fit, repeat actualZeros through its array equation:
Bank.book inclusion covers deepQuery, readSeed gives seed_congr and
readDeep gives labels_eq in reverse. Thus the full array at the paid
secret and hash is U s.seed s.hash. Shared.place and Shared.accepted
identify the other lowSlot arguments. Project equality of ordinaryNode
by Unary.Node.lo, mid and hi to get the threeWords required at each
saved address. Delete saved from PaidCells. The argument uses the
full array rather than the degree-zero projection.
