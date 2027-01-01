# The tracked tip (R.5.4.3.3.7)

Use the live-set invariant of NonceTrackedSides2752. The paired tip
must retain, in addition to the physical good path, resulting Book,
BornExtendedFor and cost, the actual path

    GoodAt p oracle (fun z : Slot h => z ∈ M) t v len

and L ⊆ M. Here M is the live set after the tip, not the input set.

At a hot half the route has zero length and the empty trace. On a miss
apply fillBothTracked at the same index and transport Growth across
the two heap frames. Prefix the twelve test steps and suffix the four
advance steps with empty lists from Sides.quiet. As with turnBorn,
the advance frame leaves memory unchanged. Transport the probe
condition along the first side and lift its right trace along the
second side's inclusion before concatenation. Both links therefore
point at slots in M.

At the paired root use the separate root packet witnesses for the
two local states. Right setup is dry. The root step lists exactly
the right cached query. It is public by publicRoot at the right
OfferAt obtained by moving through the setup and both sides.
GoodAt.singleton applies at M independent of the reply equality.
Use the original RootAnswers for the reply equation and retain the
physical Growth and RootQuery without change.

At the append step, finishAt gives Steps and the zero pass implies
resumePC outside the exit windows. Keep the empty list from quiet
at the right resume. The two lookup plans and the two pass words
give the identical cost, so concatenate at the physical length.
All frames and reserve inequalities in commitPairBorn and runBorn
are unchanged. This proves the tracked version of Append.runBorn
with the same 264 + 7*n + credit L allowance. In Book.tipRunFor use
the left prefix and GoodAt.forget for OwnerWalkFor and retain the
right GoodAt separately. The live set inclusion permits a subsequent
walk to carry the proof to the terminal Hot set.
