# A common owner cut at actual startup

In SignerLog.Scan.TargetStages.Isolated the target is

```lean
theorem actualReady (ret : LogCap.BootProof.Returned sk m h pair tree)
    (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (pick : Uniform2752.Digest.pick mark a = some p) (sa : Salt) (c : Fin (newCT 0)) :
    ∃ L : Inputs, ∀ g : Hash, RingRows.OutsideEq (mask p h) g →
      ∀ {Q : Type} (e : Atom ↪ Q) (z : Q → Ans), ReadsAtoms p g (z ∘ e) →
      ((fixedModel (height p) L e).rootOf z).Good 0 →
      ¬ (fixedModel (height p) L e).ovfOf z →
      Prepared g c (response p g) (((fixedModel (height p) L e).rootOf z).order 0)
        (ownerStart (evalWithAnswerFn h (startup sk m)) sa a p c.val)
```

1. Apply initialIssue to the returned pair. The scan carries the width-54
   table as the first component of allCounts. For the bank use banksAtBoot
   and transport through first_mem. This only requires the interval from
   0x800000 to 0xff6000. The separate high frame from OwnerStartup supplies
   the initial constants. There is no global zero assumption on HT3 memory.
2. At the installed owner use primed for the register and parameter facts,
   legal_owner for the digits and position range, startPosition for the
   token, and decoder45 with the transported constants for digit 45.
   Apply fixedClear with the masked reference oracle. Choose clearInputs
   of its endpoint now. This fixes even the unused components before g.
3. Replay to that endpoint under g and use seekInstalled. The one jump
   followed by the two charges fits 33688580 by price_bound. ExtraFrame
   through both segments, install_above and decode_above transport the bank
   interval and high frame separately. LowerBank.choices supplies Choices.
   The kept triple transfers RingFields, and activeLabels gives precisely
   the loads requested on this profile.
4. normControl identifies the physical position from the table and the pick.
   Apply Access.root with the supplied reads and the two root conditions.
   Substitute the resulting order and use normalizedPrepared with normReserve.
   All dependence of the model on the clear state precedes quantification
   over g, the cell embedding and the sample.
