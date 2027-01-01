# Replay lemmas for NonceWinnerInstallation2752 (R.13.4.3)

The old returnPrior application supplies PriorEvidence, whereas
scannedPopulation on the common base now consumes IssuedEvidence.
Only the following local facts about visits are needed here. They
can be used without the old selector or its population theorem.

1. For a receipt at a reached key, the paid record's selected word
   picks the output place by selectPhys_some, the roots equation
   and the receipt place equation. Its visit succeeds by visitSuccess
   on the returned offer and substitution of key, hash, message and
   place.
2. A successful visit at p with a word picking p rules out Blocked at
   p. Indeed, unwrap the proposed block and use the paid record's
   top and boot proofs to run planOfRetained for the singleton {p}.
   Its only required witness is the successful salt and word. Instantiate
   the plan at the failed record's word and salt constantly, at index
   zero. That record's selection and failed evaluation give a plan
   failure. The block's address equality excludes p from the singleton,
   a contradiction.
3. At fixed key, message and hash, a winning visit remains winning
   after changing salt and word to any pair still picking p. Use the
   same singleton with retainedIndexed, at index zero of the constant
   new word and salt, with the original witness. This uses no assertion
   across different messages.
4. In a FirstTrial, existence of a Shot is equivalent to HasOffer by
   shot_iff. By hasOffer_iff this is the success of the visit under the
   modified first hash. The visit avoids tag three, so off_agree and
   firstHash_off restore the original hash. Use step 3 to change the
   salt in either direction. Such trials exist by firstPaid with the
   given top and pick.

These are the local arguments of Uniform2752NonceReturnPrior. Use
them in a separate namespace so that the live signing path can apply
them without reviving the retired PriorEvidence interface.
