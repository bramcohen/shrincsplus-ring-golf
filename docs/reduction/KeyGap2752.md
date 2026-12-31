# Exact differences in Incomplete D1

Start from 96a650fc4e8526ebcbafd6b44aff652bb633392e. Keep the three
rank dictionaries and the 128-bit layout of all six pair tables.
Only the proposal passed to eval% changes. The two larger examples
retain these statements in Prefix.LoadFamily.

```lean
theorem cacheValid2 : verify (evalKey 2) 10 752 cacheData2 = true
theorem cacheValueEq2 (key : Nat) : cacheValue2 key = evalKey 2 key
theorem amountValid2 : verify (numericQuote 2) 11 1598 amountData2 = true
theorem amountValueEq2 (key : Nat) : amountValue2 key = numericQuote 2 key
```

Read records low bits first with previous key and previous answer
initially zero. Encode each key difference using a three-bit tag.
Tags 0 through 6 give 8, 1, 4, 16, 248, 2, 24 respectively.
Tag 7 uses a further three bits j followed by 4(j+1) literal bits.
Every difference lies in [0,2^32), since keys increase strictly
after the initial one and fit 32 bits. A first key of zero uses the
escape with j = 0 and a zero nibble. There is no terminating tag.

Price answers are unsigned 48-bit literals. For cache answers let
p be the previous answer and x the new one. Encode 2(x−p) if x ≥ p
and 2(p−x)−1 otherwise. The four bits before this payload give its
length in bytes, including length zero. The observed answers are
below 2^84 so eleven bytes suffice. For even payload z restore p+z/2.
For odd z restore p−(z+1)/2. This subtraction is exact because the
subtrahend equals p−x in this case.

After i records the two previous fields are those of row i−1,
the unread suffix starts at record i, and the accumulator contains
the first i original rows with row j at offset 128j. This holds at
zero with the stated initial values. The tag and length specify the
exact shifts, so the field inversions above restore the next pair.
The answer fits below bit 96 and the key fits the remaining 32 bits.
Consequently adding the shifted row creates no carry into any other
row. Induction up to the supplied count works even when the top
payload has leading zeros. Check the whole resulting number against
the pinned original before emitting source. In Lean use
`pairs (n : Nat) (cache : Bool) (word : Nat) : Nat` only to construct
a proposal and retain the same verify trees and lookup proofs.
