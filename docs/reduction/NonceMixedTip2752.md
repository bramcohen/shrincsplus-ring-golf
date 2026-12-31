# Mixed tip interfaces

Transcription of ReaderPhysicalPublic2752 at 62e02bb5d, using the
reached probes of NonceProbeReads2752. In the signatures below
q is the original hash, z the second hash.

~~~lean
def RootAnswers (q z : Hash) (p : Place) :=
  ∀ {s : MachineState}, OfferAt p s → ∀ (g : Cached.Args) (l r : Word),
    z (Cached.query s g l r) = q (Cached.query s g l r)
~~~

This is the root case of agreement on publicAt, by publicRoot at
the left state. The single hash case is reflexive. Use ProbeReads
with the actual args, owner and initial cache in place of MenuData
at Sides.runBorn and Append.runBorn. Precompose with the spill
copies and Growth.stay to obtain the two sides. After selectors,
equal args and common, apply RootAnswers at the moved left OfferAt.
Keep Joint's Growth, RootQuery and Unchanged fields on the left.

Use ResultPairFor q z, ExtendedFor q z and BornExtendedFor q z
with the old names abbreviating z = q. The right Back, Result,
reply, plan and good take z. No right growth is claimed. The
samePlan proof rewrites the right reply and uses sameSearch.
AppendNew uses this plan and the two links exactly as before.
The commit uses the two separate resume proofs and equal plans
to identify costs, prior rows and the outgoing twin index. The
unchanged left proof gives Birth. Specialize the new inputs at
the old Book.tipRun call with ProbeReads.single and reflexivity.
