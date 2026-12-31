# Product successor support for every generated item

Use ProductPhysical and ProductEdges in Product.Generated. The old
RootCostV4 rawOffersExact_terms_bound induction loses the successor
coordinate. Strengthen its predicate under all five folds as follows.

```lean
def Admitted (q j : Nat) (s : Mix.State) (tm : ExactRawTerm) : Prop :=
  ∃ t l : Nat, tm.1 = t+l ∧ tm.2.1 < 3 ∧ l ≤ s.h ∧
    s.k+s.x+s.y+s.h+t ≤ min q 9 ∧ s.k+t+l ≤ 8 ∧ t+l ≤ 4 ∧
    endpoint q j s t l tm.2.2.1

theorem admitted (q u : Nat) (R : Nat → Nat → Nat → Nat)
    (Q : Nat → List (Nat × Nat × Nat)) (j : Nat) (s : Mix.State)
    (hs : Mix.count s ≤ q) :
    ∀ tm ∈ (rawOffersExact q u R Q j s).2, Admitted q j s tm

theorem valid (q u : Nat) : OffersOK q (O q u)

theorem model (k : Fin 3) (q : Nat) :
    Model q (roundOffers (O q (Event.width k))) (G q)
      (CstPhysV2 k q (O q (Event.width k)))
```

Write n = q-k-x-y-h. Since w ≤ n, the two polynomial powers give exactly
n+1 selection slots. The outer counter starts at zero and thus t ≤ n.
The inner range gives l ≤ h. The retained branch bounds k+t+l by eight,
t+l by four and k+x+y+h+t by nine, also by q since t ≤ n. Every role
is zero, one or two. For the chord put d = h-l and c = room q s t l.
The capacity inequality gives d ≤ c. In stages 3 through 9, if 0 < d < c,
each chord entry is an endpoint. Otherwise d = 0 or d = c and the
singleton is still an endpoint. Outside those stages the singleton has
value d as required. Multipliers and quota entries only skip or prepend
terms with the same witnesses. Reversal preserves membership.

For valid, invert both list maps. Use the witnesses after substituting
m = t+l in the bank address and successor. Apply edge_ok to proposed,
edgeVec_nonneg to every coefficient and natural quotient nonnegativity to
payment and weight. Supported implies the parent count bound. Thus the
physical theorem applies with no premise on the page or receipt.
