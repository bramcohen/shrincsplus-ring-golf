# Cut the model comparison at the first installed seek

For fixed sk, m, h let S be the tree entry and R the singleton cut
PC = 0x1010. Strengthen jointSeek by

```lean
∃ r i qs, FirstSeek sk m h r ∧ StartupBanks r ∧
  Prefix image h returnedPC S r i ∧ TracePrefix h returnedPC S r i qs ∧
  ∀ q ∈ qs, common q
```

1. For any image im, take an unfinished k-step execution at s. At
   each proper prefix assume that a successful fetch is outside R
   and agrees with the installed signer. Then the installed Prefix and
   TracePrefix reach the same state at length k, with the ordered calls
   of execute im k s. Prove both by induction on k. Failed fetch,
   termination and rejected ECALL contradict unfinished. For a valid
   hash prepend hashInput s. For an ordinary step prepend nothing.
   In either branch the evaluated one-step charge leaves the successor
   state unchanged, so specialization at j+1 gives the hypothesis for j.
   The same proof works at the union cut of SignLogA5FirstReturn2752.
2. For restricted instructions, cutSite supplies the hypothesis
   independently of j. In particular ordinary Steps on restricted
   have empty trace on the installed signer by induction. For the
   legacy leaf builder use HT3Builder.within, Inside.beforeCut and
   fetch_eq. Apply builderCalls and qall_leaves_common to cover every
   query of this fragment.
3. Split boundedJoint at its existing entry, builder, first record and
   resume witnesses. Entry and resume are ordinary. The first record
   is an exact SimRun on restricted. exactCalls recovers the single
   TopHash.packet (FirstEntry.words t) on that run. Its low 16 header
   bits equal 0x3100 since the mutable fields are shifted by at least
   40. Thus the tag, layer and kind are 0, 3 and 1. Apply top_header
   and common_mk. Compose with the builder to obtain the strengthened
   seek statement with the same state, including the first inserted tip.
4. For a successful root some p it now suffices to give a walk from
   each such FirstSeek with both prefixes at R, arbitrary length,
   final PC 0x1010, nonzero x10, chosenPair = p and common queries.
   Append to step 3. Compare the length with the separately priced
   first return by Prefix.finish on the sum of the two lengths. Both
   endpoint states and lengths coincide. Finish the appended trace
   at CYCLE_LIMIT using that bound. All calls of topCall are common
   by list append, proving TopAgreement and hence CapActualCover.

This leaves the post-seek walk correspondence. Its initial heap already
contains the first tip and the walk may require a batch retry.
