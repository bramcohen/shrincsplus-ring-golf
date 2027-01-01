# First HT3 parent band

For firstTopBand put j = HT3.node f 1, i = HT3.key f / 2 and let
e be 0 for f < 312 and 1 otherwise. There are two intervals.

* For f < 312, j = 256 + f / 2 is in [256,412), so log2 j = 8
  and j − 256 = i.
* For 312 ≤ f < 412, j = 128 + (f − 156) / 2 is in [206,256),
  so log2 j = 7 and j − 128 = i.

Thus j < 412, the frame level is e and subtraction of the frame
origin from the word for j gives i with no wrap. Apply the shared
merge_word lemma to the two fields and tag 0x3200. The result is
12800 + 65536 i + 2^28 e. The index fits below 1024 and e ≤ 1,
so the field masks and the truncation to 40 bits in mergeHeader
do nothing. This gives the first parent identity with two symbolic
intervals in place of 412 closed kernel reductions.

## Local packing calculation

For branches without the upper header lemmas, reorder the three
disjuncts as (tag OR (i shifted by 16)) OR (e shifted by 28).
For words x and y with x below 2^d and y times 2^d below 2^64,
conversion to naturals removes the shift modulus. The disjoint
low bits give x + y times 2^d by nat_lor_eq_add_of_shift.
Apply this first at 16 with tag = 12800 and i < 1024. The result
is below 2^28, so apply it again at 28 with e ≤ 1. This proves
the same merge_word identity locally.
