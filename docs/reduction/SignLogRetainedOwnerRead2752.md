# Reading an occupied owner node

For a pointer z use stamp(s,z) = (TopSeek.label s z).toNat. On an aligned
slot b with b+32 ≤ 0x800000, word_eq_getWord32 and addition of small
word offsets identify the two children with the zero-extended halves
at b+16 and b+20, and the stamp with read s (b+24). Thus RowCopy
preserves the packed cell, both children and the stamp, even across
a change to the flag. Occupancy bounds a pointer below 2^32, so a
stored child link followed by zero extension recovers that pointer.

Take a Ledger witness for any occupied internal slot j,i. The tip
alternative is impossible since j < h.count. Write s for the comparison
cut, v for the record write, u for the commit, and t for the current
state. The fresh slot at A j + 32 i belongs to the commit by the
incremented count. Compose RowCopy from v to u and u to t there.
The current links therefore identify the x17 and x18 operands of s
by Record.left and Record.right. Layout.operands at s supplies their
occupancy at rows 2j and 2j+1. Compose Retains from s through u to t
at both operands to obtain equality of their payloads and stamps.
At s the two stamps agree by Hit.same. Indeed, the scan only changes
a cursor below 0x103000, and the two operands are in the record
region. The parity choice keeps or reverses the comparison equality.

Consequently PairWriteAt holds at the current node for the pair of
current child payloads, the installed header of j, and the ticket
position. The current node has StoredTag with its current stamp.
The modulus is the natural value of the word installed for j/2.
This follows from Table.modEq, Layout.parent and Fixed.installed,
using Table.fit to remove the 64-bit truncation.

On a tip, the same commit-to-current RowCopy and the Result at commit
give the cached root payload, both links and the stamp. The mask 255
takes precisely the low eight bits, hence this stamp is the response
modulo 2^120 and then modulo 256. This reading lemma does not assert
that the menu endpoints equal the verifier's unary endpoints.
