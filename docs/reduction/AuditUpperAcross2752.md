# Review of the saved upper trees

I checked §§6–8 of ReaderUpperAcross2752 at `6abafc73e` on
`bramcohen/astra-w21-measure` against the definitions at that commit.
The argument passes on paper with the stated common Tree pair.
The changes to the walk invariant still need implementation.
This review does not certify §§1–5 or supply the different-key premise.

* In Top2752ScanRep the tip stores (i,0), and joinLR gives the
  naturals of the two slotAt addresses. A slot's left or right
  equation already implies that the corresponding address fits
  in 32 bits. To recover ptr, compare the two 64-bit words by
  toNat after zero extension. No independent bound on the global
  lists layout is needed. Indexed bounds the chosen child indices
  for the actual member of es. Wf supplies the child tops. For
  pickH the zero-fuel case uses room essentially. A pickH with
  zero fuel at an internal node would otherwise give a low tree.
  At the roots 2 and 3 the fuel 9 suffices. Links is needed only
  in the join branch, exactly on its stated range.
* For selectedTop use the strengthened Exit at the value of fullPass.
  Keep the original Exit projection for success with x.top. Rewrite
  the added field by got for atPair. This avoids inferring tree
  equality from the chosen node values. The two LivePath constructors
  with positive length both carry the exclusion of 0x1010. The
  returnedPC projection of dualTrace and the two applications of
  Prefix.finish at n+k are exactly those of agreementFromPrefix
  in SignLogA5WalkCover2752. Only the new prefix needs this argument.
* SignLogIndexedBootProof2752.Returned.boot uses the same evaluated
  endpoint for both witnesses of a single paid launch. In SignSavedPath
  the saved relation reads from tree.setPC 0x1018, whose memory is
  definitionally the original memory. Its source function remains
  SaveTop.source tree. Compose low and high through the common saved
  slot. For a leaf compose the leaf equality at slot + 16. The same
  tree then links to the launch's copy. This comparison stays within
  each launch until both sides have been identified with atTree.
* In SignSaveTop the recurrence uses i/2 and i%2 for i ≥ 4. For
  4 ≤ i < 824 the parent lies in [2,412), so the common subtree at
  the parent must be up. Its child on the designated side supplies
  both pointer witnesses. At the final leaf atTree identifies only
  half 0 of the metadata across launches. SignHT3Carry.nonceValue
  takes precisely extractWord32 at 0 followed by zero extension, so
  equality of naturals suffices. Whole metadata equality across
  launches is unnecessary. For targetAcross only the low and high
  sibling words enter the label.
* For fixed key, answer_root retains the actual fullPass output.
  The common-query comparison must be applied to fullPass on the
  identified input list before mapping scanFull.pair. In the
  different-key use this is exactly where the hypothesis of a shared
  fullPass output remains. The proof makes no inference from equality
  of the two root values back to equality of the trees.
