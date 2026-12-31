# Direct ranks at the installed readout

Transcription of ReaderPhysicalNormalizedSource2752 at d8f0aeca2
and NonceSourceAudit2752 at f9febf988. Keep the grid calculation
of SignedRow.ranksOfVector once. For fixed rows, Q, sites, back,
inside and cache evidence ev use the following two inputs.

~~~lean
∀ t p, ¬ (rows t).menu.active p → RecordsLeaf (rows t).menu p

∀ (z : carrier rows Q sites × Half × Half)
  (u : (installedDraw rows Q sites back).usable z.1) (p : P),
  let t := indexAt rows Q sites back ⟨z.1,u⟩
  let w := runTrial rows Q sites back inside z
  ¬ (rows t).menu.active p → Offered w.sk w.h p →
  Count.vectorAt p (Count.physicalZeros w.sk w.h p) w.h = ordinaryVector rows t p →
  (ev.cache t).success p ∧ Count.Extracts (ev.cache t) p (ordinaryVector rows t p)
~~~

At the actual AtPlace get Offered by atPlaceOffer. The inactive
hypothesis gives RecordsLeaf, hence the displayed vector equation by
inactiveVector on the attached gate and lastKeeps. Apply the second
input. In the resulting Extracts rewrite the ordinary vector back
to the physical one, replace physicalZeros using actualZeros, and
use the tuple and word equalities from the grid. This proves
InactiveRanks. The previous ranksOfVector supplies its second input
by Vectors.atOffer and Vectors.extract on exactly this equation.

For directRows, RecordsLeaf follows by the last disjunct of the
recorded field of pinnedRow at the same p, with the given inactive
proof, position, low row or degree, and reflexivity. Specialize
the grid to u.index, u.destinationAt and u.secretAt. For the
second input the producer must supply the following two facts
with rs equal to directRows d hb.

~~~lean
∀ (z : carrier rs Q sites × Half × Half)
  (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
  let t := indexAt rs Q sites back ⟨z.1,ok⟩
  let w := runTrial rs Q sites back inside z
  ¬ (rs t).menu.active p → Offered w.sk w.h p → (d.cache t).success p

∀ t p, (d.cache t).success p → Count.Extracts (d.cache t) p (ordinaryVector rs t p)
~~~

Use the first fact on the actual offer, then the second at this
same t and p. No arbitrary active vector is assigned a successful
reading. The focused success comparison and normalized column
extraction remain separate obligations.
