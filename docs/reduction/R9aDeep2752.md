# Comparing the deep rows for two tickets at one place

The role of this lemma in R9aOwner2752 is to identify the load arguments
of the owner menu. Use RingRows.Twin on one hash with potentially different
path and guard registers. The existing Twin.Common would identify all
capture bytes. The required invariant at row entry is strictly smaller.

## Statement and invariants

For depth d, take two Start d 45 states at pc 63. Assume the words
4096, 4112, 16 and 24 agree and the values degree s j agree for j ≤ 45.
Then there are two charged executions to pc 218 at Start d 1, both
costed by blocks s d 44 and allowance 44 (blocks s d 44), and

    BufferEq (w (buffer 2)) (width d 2) u v

at the two outputs. The row degree is metadata byte 5 except for the
constant 35 at row 45. Byte 6, the capture degree, need not agree. Neither
the selected sibling index nor the guard index has to agree. For a
suffix of k rows (k ≤ 44) start instead at row k+1, and require equal
x3 and equal active source buffer if k+1 ≠ 45. At k zero the PC is
already 218. The predicate Common below consists just of the four equal
words and degrees, all preserved by Frame. The source-buffer and radix
condition is Twin.ReadyPair.

## Comparison

1. Use seed_exact, pair_exact and link_exact independently. seedQ uses
   only the first four common words and the serial base, pairQ uses the
   header, pad, serial and six child limbs, and linkQ the header, pad,
   serial and three running limbs. The existing reply lemmas give equal
   running limbs and radix after each call. Each call preserves memory
   above the packet.
2. At pc 193 compare only the running value, radix, base and serial,
   and track that both x30 pointers are in the low path area. Apply
   turn separately. The path and guard writes can take different
   branches, but every Marked writes only three limbs at its pointer.
   The path slot 8224+32j for j ≤ 45 ends before 9696, as does the
   guard at 8192. Hence every previously equal word at or above 9696
   stays equal. The values pass through both tests unchanged and the
   PC depends just on base versus serial. Induct on remaining degree n.
   At zero stop at pc 203. Otherwise call links, decrease the serial by
   256 and recurse, charging at most 10+37n on either side. The two
   execution lengths need not coincide.
3. At entry to the column x31 need only agree on being zero. This test
   is equivalent to j ≠ 45 by Tags.guard and Tags.seed. For the seed
   branch both bases are initial i j. In the other branch the indices
   2i and 2i+1 modulo 2049 lie in the preceding active width, so
   gathered supplies equal live children. In either case launch costs
   at most 54 and one hash. The two Site proofs give the low path
   pointers and serial. Apply step 2, then saving and saved. These
   cost six more instructions and commit the same endpoint triple.
4. Induct on columns, keeping the established output prefix, the full
   active input and the zero test. All buffer lanes have address at
   least 0xa8000, so the weaker preservation from step 2 suffices.
   The last column gives equal radix since width is positive. Use
   setup_exact and finish around the columns. The latter swaps the
   buffers and preserves radix. Apply one_row and induct down to row
   two, transferring the tail price with Frame.blocks_eq.
5. The resulting equality is on the live source of the row-two copy.
   At 4 ≤ d ≤ 6, width d 2 = 8·2^d. Copying those lanes to the labels
   area gives SameLabels. This result concerns the functional endpoint
   inputs only. Search order and the typed return still require the
   owner traversal. In particular an arbitrary retained return need
   not already come with the first-pass win used by WinningOrder.
