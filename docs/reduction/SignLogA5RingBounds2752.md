# Physical ring bounds at the first seek

For a state s put

    fits s p r := (s[p+16] ++ (s[p+8] ++ s[p])).toNat < 2^121*r
    small s r := (x15 ++ (x14 ++ x13)).toNat < 2^121*r

where the registers in the second line are from s. The additional conclusion
at the end z of the 44 ordinary rows should be

    fits z 8192 135 ∧ ∀ j, 2 ≤ j → j ≤ 45 → fits z (slot j) 131.

The extra hypothesis at entry a is

    (extractByte (a.getMem (addr 45)) 6).toNat ≤ 13.

Use InRange as before. The weaker InRange.digit alone does not suffice.
Take row 45, column zero, sibling digit 34 and the first unary answer
with third limb 131 and other limbs zero. This is in range for degree
35. The sibling receives exactly 131 times 2^121. This example concerns
the abstract row hypothesis only. Actual decoding rules it out.

## The exceptional digit

In RingDigits.end_bound specialize end_bytes to offset 5. The guard
alphabet supplies its second nibble at most 13, before the weakening
to 35. Specialize seq1 at 5160 and use guardOK at u/255/255%255.
The decoder frame and collect give the bound at 5165. Pass it through
Ordinary.saved at index 45 by read_digits and through Frame on addr 45.
No change to the degree of the loop is needed.

## The reader and the serial induction

Seed gives small 131 by x15 = 0 and sets x3 = 135. With digit D the
remainder of limb two modulo the incoming nonzero x3, pair and link give

    lo + 2^64 * (mid % 2^57) + 2^121 * D.

Indeed the OR has disjoint ranges at bit 57 and the remaining quotient
D / 128 occupies the high limb. Pair preserves x3 and link sets it to
131. Require x3 = 131 at entry to every non-seed row. For a column with
base B and current serial B + 256*n, use

    x3 = 131 ∨ (j = 45 ∧ n = 35 ∧ x3 = 135)
    small s 135
    (j ≠ 45 ∨ n ≠ 34) → small s 131.

The seed starts at 35. A unary step from 35 may give only small 135 at
34. Every other unary step has incoming 131. A pair starts with 131.
The two optional writes preserve the registers. Exit at zero always
has x3 = 131, which passes through saving and row changes. Each row has
positive width, so the next row inherits that radix from its last column.

## Writes and copies

Track the predicate fits on whole triples independently of lane agreement.
For one test at p, if it writes, the triple at p is the register triple.
An unequal tracked base q differs by at least 32, since bases are 8192
or 8224+32*j. Thus its three lanes survive. At the exceptional serial
34 the sibling test cannot write. In fact equality of serials would give

    64*i + 34 = 64*sibling + digit

by cancellation, with no 64-bit wrap for i,sibling below 2049 and
j ≤ 45. Reduction modulo 64 contradicts digit ≤ 13. The guard always
accepts the weaker bound. Consequently every turn preserves all previous
fits predicates, and establishes the appropriate one on a matching tag.
The packet writes end below 4192 and the buffer writes start at 0xa8000.
Use this preservation through the remaining turns, columns and rows.
The InRange.path and InRange.last witnesses give the two kinds of matches
at their respective rows. This proves the displayed conclusion for z.

Finally guard_triple and sibling_triple read the three lanes copied to
index 1 and indices 4+i with i < 44, respectively. Row2.src 8288 i
is slot (i+2). Apply guard_capacity and mark_capacity_all, then transport
through the menu clear to obtain RingFields k at the physical first seek
for every profile k.
