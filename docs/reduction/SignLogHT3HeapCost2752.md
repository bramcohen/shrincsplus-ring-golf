# Lean cost plan for SignLogHT3HeapReturn2752

Keep the proof at a symbolic heap H, shape S and frame j. Use
SignLogHT3BatchDescent2752 for the exact simulation allowance and
SignLogHT3SliceEntry2752 for the independent operational bound.

1. Define the two child bounds per entry. Prove the flatten projection
   by structural induction with an arbitrary final heap agreeing on
   the subtree. Keep the top-list equation and all internal bounds
   in one conjunction. Use descending_start for the simultaneous
   physical projection, including at a picked exit. This avoids a
   second shape induction on physical pointers.
2. Add the abstract bounds to batchNode by PathInv. Reuse moreB_indices
   for added entries. Induct only on the remaining pair list in useB,
   since each miss appends one entry with the current two indices.
   Use Completed to transport every other frame by prefix length.
3. Prove physical membership and link extraction once for a general
   Node. Instantiate the same lemma from BeforeBatch and FinishedFrame.
   Use out_eq, out_facts and the capacity inequality instead of checking
   the 822 concrete base addresses.
4. Separate the caller separation calculation, the direct exit and the
   retry start. Keep the ideal fill result opaque until the local
   decision. Use fill_run, fillP_indices and root_offer. Reuse the
   finished tip theorem. In a single join reuse complete_w_bound,
   use_entry1 and use_finish. Isolate arithmetic for the COMPLETE
   word and memory preservation from each SimRun.bind.
5. Induct on n with the unevaluated sum of costs. Reuse existing
   proofs of the cursor, frozen lookup and stable filter loops.
   Apply top_priced after the final return. Neither the 822-step
   recursion nor the allowance is reduced at a numeral.

Each part should depend only on the preceding interfaces it uses.
Probe each new public theorem. The expensive operations are importing
the simulation graph and exposing concrete trees to definitional
equality. Keep the two children generalized in helper lemmas and use
the existing partition and disjointness theorems at the root.
