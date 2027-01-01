# Move the selected builder marks to their actual readers

W21.142 applies NonceUpperMarks2752 and NonceOwnerBank2752 at e94cee8eb.
For one reached pair define SameMark l r b d j by existence of one
reference X giving MarkRead b at slot b d j on each receipt's
callback b. Retain the same X by MarkRead.move to revealAt b on each
side. For each offset through 16 use KeptHead.carry with the receipt's
own Front and Held. The bound is mark_nat using slot_lt with d below
chains and j at most rounds, as in KeptHead.fieldEq. Compose the three
equations of FoldRound.Represents.parts to obtain threeWords.

Use only the following instances in the consumer.

| builder | reader | d | j |
| --- | --- | --- | --- |
| ht2 | ht1 | i < 21 | 53 minus the digit at the left ht1 stop |
| ht1 | ht0 | i < 22 | 42 minus the digit at the left ht0 stop |
| ht0 | owner | i in Fin 21 | 53 minus decoded of the left owner answer |

All subtractions are natural. The rounds bounds include the endpoint
when the digit is zero. By unfolding LowerLeaf.markAddr and slot the
three locations reduce respectively to Reveal.Lower.source .two,
Reveal.Lower.source .one and winningMark. OwnerCodec.tip only changes
x17, so all three memory reads survive there. For HT2 selectedWords
apply the preceding Receipt.At.topSelected with the actual reached
proofs, packet agreement and PaidKept witnesses. Package the 65
selected upper and 21 bank comparisons together for the two receipts.
No extra marks, equal pointers or conclusions about another receipt
are required. A matching endpoint alone would allow two distinct
nodes before a constant transition. Hence retain the specific forward
value in SameMark as required by the builder argument.
