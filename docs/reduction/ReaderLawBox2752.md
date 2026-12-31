# Sparse coefficients in the retained arithmetic trees

W19.20 covers the 14 functions t0 through t13 of
Uniform2752RetainedArithmeticData at b24ab5a60. This is the
5239877 B supplier module in HeavyResourceChecks2752, outside S.
Keep the original conditional trees and replace just the 2697
hexadecimal leaf expressions by reified natural numbers. The
method uses sparsity within a leaf. It does not require any
two leaves to be equal.

## Format

Use C,H,M from the corresponding box. For the leaf at zero-based
text position i put (c,m) = divmod(i,M) and w = width c m.
The width is in 16…70. Encode H groups, least significant first,
of stride s = 16*(w+1)+9 bits. The encoder must check that the
residual after H groups is zero. This check and the comparison
of complete naturals make correctness independent of the order
in which the decision tree visits leaves.

Write a zero group as a single zero byte. For any other group
write a one byte flag of value one, then the following fields
as little-endian bytes.

* Two bytes for the high nine-bit exponent.
* Two bytes for the 16 marks. Bit j is the high bit of the
  j-th (w+1)-bit field.
* Eight bytes storing sixteen lengths in four-bit slots.
  Length j is the shortest byte count for the low w bits of
  field j. Zero uses length zero.
* The low parts in field order, each in its specified length.

Pad only the end of each leaf with zero bytes to a multiple
of four. Use the same printable base85 transport as SizeTrades2752.
Every four-byte block is less than 85^5, so its five digits
recover the block exactly with leading zeros. The script checks
that quotes and backslashes are absent. Decode one leaf at a
time inside eval% and insert the resulting Nat literal. Leave
no parser, lookup of a dictionary or byte loop in a kernel
reduction of t0 through t13.

## Inverse and proof boundary

Let v be the residue of field j modulo 2^w, and b the quotient
of that field by 2^w. Then b is zero or one. The length of v
is at most nine bytes, so a nibble suffices. Successive division
by 256 recovers v from exactly the declared bytes by induction
on the length, with the empty byte string giving zero. The
two fixed masks supply that length and b by shift and remainder.
Thus v + b*2^w is exactly the field. Its strict bound 2^(w+1)
prevents any carry into another field. Adding all 16 shifted
fields and the exponent shifted by 16*(w+1) recovers the
group by 16 steps of Euclidean division. The zero branch
consumes one byte and gives the same result for a zero group.

Induct on H with an arbitrary following suffix. At the step
consume the first encoded group, use the induction hypothesis
on the quotient by 2^s and return the group plus the quotient
shifted by s. This leaves the suffix intact. At H=0 the
checked residual is zero. The suffix at the root is therefore
exactly the padding. The decoder can check length, field
bounds and final cursor as in the pilot.

In particular a marked zero is different from a zero field.
The mark controls the additive correction under splitDecode
even when the low part vanishes. The method retains the mark
independently. Structural induction on the unchanged conditional
tree now gives equality at **every** input, including out-of-range
inputs that reach a final branch. The induction uses the same
test at each interior node and the exact integer equality at
each leaf. Keep all LawBox.Valid proofs and both directions of
the original arithmetic checks. The pilot is not a substitute
for their replay.

## Pilot and price

Run scripts/ReaderLawBox2752.py from the repository root.
All 2697 whole integers matched. The 35265 groups contain 4753
empty groups. Of 564240 coefficients, 259025 have low part zero.
The largest encoded leaf has 1400 characters. SHA256 of the
encoded leaves in numerical tree order and source order within
a tree, each followed by LF, is
a9787045ada30b254f67c6660ad1e0408b4aa968d3f376ba18440315c9be5396.

The tree lines total 4512536 B excluding LF. Replacing 4449222 B
of literals by 1949090 B of payload saves 2500132 B gross.
Reserve 200132 B for 2697 calls, the decoder, imports, any
chunk wrappers and formatting. That leaves 2300000 B net and
a 2939877 B module estimate. Allow 180 additional CPU seconds
for parsing and reification, roughly 67 ms per leaf, pending a
full queued pilot and peak measurement. The literal alternative
buys back that time. If per-call overhead is high, group the
generator calls by tree while retaining constant-cost leaf reads.

Count only the actual b24ab5a60 supplier or a verified equivalent
copy. Do not also count a combined Arithmetic variant, eliminated
boxes or a wholesale replacement of the tables. The change is
separate from donor words, selection lists, dated rows and front
checks. No credit against the initial two-root projection.
