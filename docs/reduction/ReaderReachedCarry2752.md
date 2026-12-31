# Payment carries at reached stops

W21.160, NonceUpperAcross2752 and ReaderInstalledProducer2752 §53.
On a5a95a128 strengthen Search.commonWon with the same arguments to return

~~~lean
    (∃ (I : Inputs) (G : Heap), Won l I G t ∧ Won l I G b) ∧
      (result x l).2 = (result y l).2
~~~

In the successful branch retain both base and chosen builds from commonInputs.
Run both left models, and replayWon both right models with the common side
and agreement on the public suffix. Apply Won.shared to each base with
itself at its base place, and to the chosen models at x.p. Transport
the right chosen Picked to y.p by place. Use ModelRun.selected and
ReplayWon.selected with the row and cursor reductions by layer.
Apply selectedAcross from ReaderInstalledSelectedResult2752 at ddf80cc48,
using the two independent lists and the chosen SameCells.

Delete the incoming field from PaidCells at 90b74f20c. In paidComparisons
specialize this strengthened theorem at ht2 with reflexivity, then ht1
and ht0 with congrArg Prod.snd on the preceding pair equality. These
are definitionally the next input equalities by R9aPaymentTag2752.
Use the existential projections for MatchedChoices at the three stops.
