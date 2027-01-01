# One leaf input per exterior

Fix a layer l, tree word x, seed words K and reference hash h. Let h' agree with h on all queries permitted for address zero (the leaf row at p). Then for any two builder starts s and v at the base of l with stack 0x18d0, the same seed K and x11 = x, any Built l h s t and Built l h' v w have equal source words for all f < leaves l and k < 9.

To prove this, replace x1 in s by 0x136c. Both hashes admit build_prefix there. Both endpoints are at 0x136c by Built.pc, hence satisfy the actual stage stop. The two prefix traces have the prescribed block count. Apply installedQueries to the reference trace paired with itself, at address zero. Thus the hashes agree on all its queries. complete_unique gives identical endpoints. Apply A5.agreement separately on each side, using that replacing x1 preserves x11 and the two seed words. This use of a fresh return link avoids claiming that a normal builder return at resumePC ends the whole stage.

In the application h and h' are the same row projection of the exterior and its installation. A query permitted at address zero cannot belong to the installed region, since that would equate address ranks zero and a positive layer index. Thus extend_out proves agreement before projection, and projection uses the same test on both sides.

Choose a reference builder with pc, x2, x11 set explicitly from the common launch and the decoded tree. Use its triple array, padded by zeros, together with x as the logical Inputs. A5.flags proves the required bit bounds. Every actual entry preserves the seed words at 16 and 24, and the four leading instructions preserve them and x11 while saving x11 at 0xb2008. Built.fixed preserves the latter slot. Thus Source holds with these same Inputs for every actual builder.
