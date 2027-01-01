# Least supported Product receipt

In ChainDetailed.Product.Generated use the exact offers O and guard G of
ProductPhysical. Define the following with Page from ChainDetailed.

```lean
def sweep (f : Nat → ℚ) (r : Nat) : Nat → ℚ
  | 0 => 0
  | d+1 => max (f r) (sweep f (r+1) d)

def hull (f : Nat → ℚ) (r : Nat) := sweep f r (49-r)

def price (B : Offers) (j : Nat) (s : Mix.State) (V : Page) (r : Nat) :=
  stepSum V (j+1) r (B.payment j s) (B.items j s) / 2^68

def layers (B : Offers) (g : Mix.State → Nat → ℚ) : Nat → Page
  | 0 => fun _ s => hull (g s)
  | d+1 => fun j s => hull (price B j s (layers B g d))

def page (B : Offers) (g : Mix.State → Nat → ℚ) : Page :=
  fun j => layers B g (11-j) j

theorem receipt (q u : Nat) :
    Receipt q (page (roundOffers (O q u)) (G q)) (roundOffers (O q u)) (G q)

theorem least {q : Nat} {V : Page} {B : Offers} {g : Mix.State → Nat → ℚ}
    (R : Receipt q V B g) (j : Nat) (hj : j ≤ 11) (s : Mix.State)
    (hs : Supported q j s) (r : Nat) (hr : r ≤ 48) :
    page B g j s r ≤ V j s r
```

Sweep takes the maximum of zero and the next d values beginning at r.
By induction it is nonnegative. For r ≤ 48 unroll one step, obtaining
the maximum of the current value and hull at r+1. Thus hull is decreasing
and dominates the input. If a nonnegative decreasing row dominates the
input on 0 through 48, it dominates hull there. Induct on remaining
length, using the next-lane inequality for the tail, and zero at empty
length. No hypothesis is needed about lane 49.

Layer zero supplies the guard. Before time eleven unroll 11−j as
(11−(j+1))+1. StepSum reads only time j+1, so the tail can be replaced
by page. Multiply the resulting dominating inequality by 2^68.
For rounded offers take the preimage of each mapped item and use
ProductItems.valid. Rounding increases its weight and keeps successors
and coefficients unchanged. These facts give every Receipt field.

For least use descending induction on j. At time eleven apply the hull
comparison to R.last. At earlier times all positively or zero weighted
successors are supported by R.wt. Apply stepSum_mono' on their lanes
using the induction hypothesis, divide by the positive scale, then use
R.step. Apply the hull comparison using R.nz and R.anti. This proves
minimality only for identical offers and guard. In particular it gives
no claim that a different rounded bank passes the root ceilings.
The definition is a specification. Dense recomputation of the tree is
not a feasible numerical strategy, so retain the original state keys
and materialize one layer at a time for future comparisons.
