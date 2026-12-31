# A separate small-marker menu for each selected case

The last theorem ticketJoint in Uniform2752InteriorParamMenu at
5efba78c4 asks for one rate at each width and load that works
simultaneously for all selected cases. There is a shorter obligation.
In the namespace and opens of that module the target is

```lean
theorem caseTicketJoint {f : Kernel}
    (checks : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∀ c ∈ cases selected k q, ∃ rate,
        Nonempty (SourceCheck (fromTickets k q lo hi (menuAt q rate)) c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2
```

The exchanged quantifiers matter. Changing the rate can change the
length of the small tuple and the mass of an individual description.
There is no need to compare these masses across rates.

## Pointwise lemma

Fix k, q, lo, hi. Write S(v) for the source at rate v. For any
function v from Case to ℕ, any a, r satisfying interiorD and Helpers.A,

    1 ≤ ∑ c ∈ cases selected k q,
      (S(v c)).family.toPaths.sched selected c a r.

Indeed, the base key of (S(w)).family.data a r is independent of w.
Unfold fromTickets, physicalSource, tapeSource, onTape, Recipe.draw,
measured and descKey. The triple bit is the test on ordered thinned
large arcs, the date is failureDate, and the exit scalar is adjusted
applied to the nine cardinalities of exits from the tapes. All three
are independent of the menu. In particular, measured overwrites the
raw block exits. The equality of these keys for any w and 0 is
definitional.

The key for w=0 is valid by Family.valid. Apply PathKey.unique at
selected and q>0 to obtain a matching case c₀ in the case set.
Now work only with S(v c₀). Every x of nonzero Family.mass on this
draw has its descKey equal to the base key by DrawData.key_of_mass
after unfolding Family.mass on the event. It therefore matches c₀.
In the definition of schedule the filtered sum at c₀ equals the sum
over all x by zero extension. This last sum is at least one by
Source.covers. Bound it by the full displayed sum using
Finset.single_le_sum with PathsAt.nonneg at each other case's own
source. Existence of c₀ is enough. Outside the event the indicator
is zero and the same nonnegativity bound applies.

## Passing to the joint price

At fixed k,q choose v on the subtype of cases from checks and extend
by zero elsewhere. Define s c to be the schedule from S(v c) evaluated
at c. In unroundedPair use the pointwise lemma in place of PathsAt.dom
when moving the finite sum through the two averages. The resulting
term at each c is exactly the left side of SourceCheck.bound at
S(v c), so the rest of unroundedPair applies unchanged. In particular
W is nonnegative, the common kernel remains f and the right side is
handoff times exactPair f k q. Use this inequality in joint_of_rows
with the same Helpers cover, spill_ceil and exactTotal price as in
unroundedJoint. This proves caseTicketJoint.

The change costs zero ticks. It still requires a valid SourceCheck
for each case, including a quote uniform over that case's supported
traces. Choosing a different rate after seeing a trace, helper label
or small tuple is outside this result. Estimate 4–7 kB of additional
Lean and no extra numerical certificates.
