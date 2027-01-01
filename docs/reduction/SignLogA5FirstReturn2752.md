# First-return projection for A5

Use the installed HT3 walk to remove all pricing, heap, memory, and
prefix premises from the model comparison interface. Write

```lean
def topCall (sk : SecretKey) (m : Message) :=
  selfRunUntil image (fun s => s.pc = 0x1010) CYCLE_LIMIT
    (Signer.Entry.treeState (tailEntry sk m))

def TopAgreement (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node) : Prop :=
  let t := (evalWithAnswerFn h (topCall sk m)).1
  t.getReg .x10 ≠ 0 ∧ chosenPair t = p ∧ ∀ q ∈ calls h (topCall sk m), common q
```

The main lemma is TopAgreement sk m h p → ∃ t, Returned sk m h p t.
For CapActualCover it suffices to establish TopAgreement whenever
evaluation of root scanFull sk is some p. An ordered equality with the
model call list implies its third field via root_common, but the field
also accepts a direct per-packet argument.

1. Use the cut C(s) = either s ∨ s.pc = 0x1010. On every strict prefix
   of the first seek Within puts the source in the restricted address
   interval. Its lower bound excludes all three PCs. Repeat withinPrefix
   with C. At the first seek apply the walk and terminal LiveSegment
   proofs, using toPrefix with this same cut, since a fetch in restricted
   gives the same interval. Composition reaches t at PC 0x1010 within
   31226465 + 4087765940 = 4118992405 steps and keeps the FirstSeek
   and WalkReturn witnesses.
2. For a prefix at C, simultaneously project to either and the singleton
   return cut, preserving one ordered query list. Induct on the length.
   At zero the states agree and the list is empty. At a successor use
   Prefix.split. The first source misses both cuts. Cancel the ordinary
   or valid hash step under C and prepend it to each smaller prefix.
   The lists respectively prepend nothing or the same hashInput. This
   argument recovers the trace even though the priced path erased it.
3. Finish the singleton prefix at t by reflexive steps for the trace
   and Endpoint for the state. It fits within CYCLE_LIMIT. This
   identifies t with the evaluated topCall and the recovered list with
   its actual calls. On a nonzero flag use jointHit on the either
   prefix to obtain Chosen, log zero, the two seed words and BootSpan.
   Rewrite Chosen by the pair equality. The either trace, the common
   field and 4118992405 ≤ 4416094483 complete Returned.
4. Apply actualCoverOfReturned. This proves no model agreement by
   itself. In particular a nonzero flag alone does not identify which
   two labels were selected.
