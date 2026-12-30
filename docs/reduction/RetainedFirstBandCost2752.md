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
