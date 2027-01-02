# Variable widths in the shared edge bank

W21.56 changes the data supplier for sharedRawRankGroup only.
Keep each original index case and empty default, all 128 sub-banks,
unpackCompactEdge, parseRankGroup and sharedEBank_eq. No group
index or endpoint permutation is needed.

At 315d20a4c, Uniform2752FinalPProductCellCommon reads a byte of
endpoints, a 21-bit mask and one 60-bit field for each set bit
in increasing order. The 5,138 literals use only 95 masks.
Use one global ascending list of these masks. Encode each of the
234 groups separately as follows, low bits first.

* Write the count in 6 bits, then for each edge write its endpoint
  byte and the 7-bit index of its mask.
* For each present positive weight v write j = floor(log₄ v)
  in 5 bits, then v in 2j + 2 bits. Since v < 2^60, j ≤ 29.
* Zero extend to a multiple of 32 bits. Send the bytes little
  endian, encoding successive four-byte strings in Python b85
  order (big endian within each block, five ASCII digits).
  No partial block or escape sequence is needed.

For the candidate use eval% on each string to produce List ℕ
before the old parser. Reverse the two byte orders in the proper
sequence. Take fields by remainder and quotient with powers of two.
The statement for the inner decoder in a proposed Lean transcription is

~~~lean
theorem pop_push (w v tail : ℕ) (hv : v < 2^w) :
    ((v + 2^w * tail) % 2^w, (v + 2^w * tail) / 2^w) = (v, tail)
~~~

Both coordinates follow by division with remainder since hv
makes v the remainder. First recover the count, endpoint and mask
index. Induct over the set bits. Recover j before v, so the next
unread tail starts at exactly the next field. Put v back at
29 + 60r for set-bit ordinal r starting at zero. These disjoint
positions restore the original integer. Induct on the count for
the group, leaving only zero padding. Check valid mask indices,
field lengths and final padding when generating the candidate.
Preserve the existing kernel comparisons for the resulting data.

Run `python3 -I -B docs/reduction/scripts/ReaderEdgePack2752.py`.
All 234 ordered lists round trip exactly. The decimal mask list
takes 548 B and the strings take 194205 B, at most 2050 B each.
Their LF-delimited SHA-256 in source order is
69425ef5f0fcd3035c23173fc497084866aef2017eb2e398aa5e08ab51af1a79.

Price against the 380164 B payload left by S10 at b2173cee2,
keeping its 35000 B allowance. Deduct 194753 B, then 96384 B for
SS6 at 20 percent of the 481916 B residual EBankDefs in
SourceStructure2752. Reserve another 19027 B for syntax and helpers.
This leaves 70000 B incremental if SS6 uses that prorated share.
Replace the EBank part of SS6 with this encoding. If SS6 had been
allocated more to this file, reduce the extra credit byte for byte.
At most 185411 B gross remain beyond S10 before SS6 or the extra
reserve. Full generation of the same table is mutually exclusive.

At 0.1 ms per base85 block and 0.1 ms per weight, the 38841 blocks
and 40158 weights give 7.8999 CPU seconds. Reserve 10 seconds total
including group assembly, without credit for the prior decoder.
This is a sensitivity estimate pending a matched trial. Security
charge is zero. No Lean run was made.
