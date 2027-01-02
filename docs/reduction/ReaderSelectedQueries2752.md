# Four selected queries for one reached pair

W21.137 specializes NonceReadout2752, NonceUpperMarks2752 and the
DirectGate rule at 109d2a969. The extra inputs are Bank.book ⊆ D and
DirectGate.Fixed s.menu as in directFixed. The inventory still needed
is the W21.136 physical cells with callbackPairAt and the owner answer
removed, and with equality of the four Retained.pair values and the
selectedWords on each upper return added. The intended result is

~~~lean
theorem reachedComparisonsOfCells (hb : Bank.book ⊆ D)
    (fixed : DirectGate.Fixed s.menu) (cells : s.ReachedCells D) :
    s.ReachedComparisons D
~~~

1. At each receipt obtain the fitted gate, attachment and Keeps from
   Fits. Signing.menu changes only payload, so the direct recorded and
   fixed predicates are unchanged. DirectGate.read identifies the
   actual trial reply with s.hash at that one direct query. Apply
   Receipt.At.hash. Do this separately for the second receipt, only
   after identifying its query. The set D and the two reached payments
   are unchanged. Keeps by itself has a freeP exception. In particular
   two arbitrary tables can agree outside a singleton and disagree on
   that singleton. This is a counterexample to using only such an
   agreement at the exceptional query, not to the installed theorem.
2. For a CallbackAddress use CallbackAddress.packet in reverse.
   query_word and callbackTag give word zero as 4 + 256 times the
   layer plus 4096 times the leaf. drawLeafSmall bounds the leaf by
   4096. There is no 64-bit wrap. Its residue modulo 256 is 4, so
   DirectGate.offer applies. On the owner use Front.drawAddress
   with Held, then CallbackAddress.owner. Shared.accepted and
   equality of Retained.pair at zero identify the requests.
3. For each upper stage unfold the proof of StageReturn.draw up to
   Preserved. StageReturn.address and CallbackAddress.upper identify
   the actual request. callbackPairKept replaces the pre-state pair
   by the pair at first. Keep both Completed and Back proofs. As in
   KeptHead.draws, use stages.zero, one, two at indices 1, 2, 3.
   Shared.accepted and the matching Retained.pair identify each
   request. Rewrite the second completion with the local reply
   equality. Together with the selectedWords on those two first
   states this constructs callbackPairAt.
4. Apply Receipt.Shared.compareReads. No statement compares all
   callback answers on a pair of oracles. The four operand pairs,
   selected word reads, and other physical cell comparisons remain
   to be identified from the two runs.
