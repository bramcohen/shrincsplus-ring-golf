# From live menu estimates to the exact band schedule

In InteriorFold.Joint.History on the int3 joint branch, use the following
tests. All right sides come from the original book. No positivity of
a weight W or cancellation of W is required.

```lean
def LiveChecks (f : Kernel) : Prop :=
  ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
    ∀ c ∈ cases selected k q, (∃ a r, caseMass k q lo hi c a r ≠ 0) →
      ∃ v : Bucket q → Ticket → ℕ, Nonempty (SourceCheck (varyingSource k q lo hi v) c f)

def BookTests (f : Kernel) : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 →
    257 * pairY f k q ≤ 256 * pairY bookKernel k q

theorem priceIff (f : Kernel) (k : Fin 3) (q : ℕ) :
    handoff * (∑ c ∈ cases selected k q, kernelCost f k q c) ≤ capacity k q ↔
      257 * pairY f k q ≤ 256 * pairY bookKernel k q

theorem roomOfLive {f : Kernel} (checks : LiveChecks f) (price : BookTests f) : Room

theorem pooledOfLive {f : Kernel} (checks : LiveChecks f) (price : BookTests f) :
    Sound bookKernel pooled

theorem jointOfLive {f : Kernel} (checks : LiveChecks f) (price : BookTests f) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

Fix a width and load. Both cost sums have the same strictly positive
denominator. Move it outside each sum and cancel. Multiply by 256
and commute the factors to obtain the stated integer comparison
in both directions. Sum the case indicators above the event indicator
using caseCover on hits and casePositive on misses. Average twice.
For each case with a witness, caseBound followed by SourceCheck.bound
pays the average. If no witness exists, its mass vanishes pointwise.
It costs zero, which is below any natural kernel cost times the handoff.
Summing and using priceIff proves Room. Apply pooledSound and jointOfRoom
from JointPool2752. The price test concerns the sufficient estimate
before averaging slack. Its necessity for that estimate does not imply
its necessity for the actual event. Physical estimates and the numerical
tests for a concrete kernel remain separate obligations.
