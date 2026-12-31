# Shared four-date checks for the nine retained endpoints

Start at dd3892580 in the Retained.Recorded namespace of
Uniform2752RetainedConcrete. Keep DateBlock, joinDates and ofDelta.
Use the following additional declarations.

```lean
def dateOK (e j : ℕ) (b : Bool) : Bool :=
  @decide (supported 1 j b → Delta e j b)
    (by unfold supported Delta Raw.Valid; infer_instance)
def four (e lo : ℕ) : Bool :=
  (List.finRange 4).all fun k =>
    dateOK e (lo + k.val) false && dateOK e (lo + k.val) true
theorem ofFour {e lo : ℕ} (h : four e lo = true) : DateBlock e lo (lo + 4)
theorem nineBlocks {e : ℕ}
    (a : four e 0 = true) (b : four e 4 = true) (c : four e 8 = true)
    (d : four e 12 = true) (f : four e 16 = true) (g : four e 20 = true)
    (h : four e 24 = true) (i : four e 28 = true) (k : four e 32 = true) :
    DateBlock e 0 36
```

For each supported j from lo through lo+3, the natural difference
j−lo lies in Fin 4 and adding lo gives j. The all check at this index
supplies both Boolean cases by the conjunction rule. Invert the
decision for the requested flag. Apply its implication to the given
support proof and use ofDelta. This establishes ofFour for arbitrary
lo, without assuming j is inside the global table. Conversely a check
of all supported deltas in that interval suffices by decidability.

Apply ofFour to each of the nine hypotheses. Join adjacent intervals
by joinDates starting with [28,32) and [32,36) and then prepending
each interval down to zero. Inductively the right-hand proof covers
the suffix starting at the new interval's upper bound. Thus each
date in [0,36) occurs exactly once. Instantiate at each of the nine
existing endpoints and discharge the nine closed premises separately
by kernel decision. Preserve all bucket statements and the endpoint
elimination. The prior individual dates names have no other source
client in the parent tree.

For b false all 36 dates are supported. For b true the condition
is 6 ≤ j+2, so indices 0 through 3 are excluded. Thus 9 times
(36+32) = 612 supported comparisons remain. Dropping the implication
would add 36 unsupported obligations. A trivially true unsupported
case cannot discharge any supported comparison. No size credit
until the combined kernel and caller checks succeed.
