# Sibling data at different physical addresses

Use the exact related_observed of [TicketPaths](TicketPaths2752.md)
in PathWire. At f5eb03ca3 import Uniform2752NonceOwnerObserved.
Keep the existing OwnerRead and PathWire namespaces. For the general
relation, induct on d with j+d equal to top (owner k). At d zero
rewrite both observed_top equations, then split the common bit.
At d+1 apply the induction at j+1, take the chosen pair and use
down. Rewrite both observed_next equations in that result and split
the bit at j once. This proves the two projections at every height,
including zero. This induction never makes an assertion about the
children of a tip.

In Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead,
write the relation from [ComparisonReview](ComparisonReview2752.md)
and the weaker output specialization as follows.

```lean
def Together (d : ℕ) (s t : MachineState) (j : ℕ) (a b : Word) : Prop :=
  j ≤ d ∧ ∃ w : List Bool, w.length + j = d + 1 ∧ ptr s w = a ∧ ptr t w = b

theorem togetherDown {d j : ℕ} {s t : MachineState} {a b : Word}
    (h : Together d s t (j+1) a b) :
    Together d s t j (Lower.children s a).1 (Lower.children t b).1 ∧
    Together d s t j (Lower.children s a).2 (Lower.children t b).2

theorem pairedWords (K : Fin 4) (r : ℕ) (s t i u : MachineState)
    (same : ∀ w : List Bool, 1 ≤ w.length → w.length ≤ top (owner K)+1 →
      PathWire.words i (ptr s w) = PathWire.words u (ptr t w))
    (q : ℕ) (le : q ≤ top (owner K)) :
    PathWire.ownerNode K r (observed K r s) i q =
      PathWire.ownerNode K r (observed K r t) u q
```

For togetherDown the length equation and upper bound force a
nonempty word. Append false or true. Length increases by one and
the height decreases by one. Apply ptr_append to both states, then
evaluate edge on the appended bit. The top witnesses are [false]
and [true]. Use related_observed with Together, select the sibling
at top (owner K) − q and unpack its word. Its length is q+1, so
same supplies both data words at the two separate pointers. This
is the ownerNode equation by definition.

No hypothesis identifies the two allocation addresses. The assumption
same concerns the actual later memories i and u read through the
original pointers. It still requires physical replay. A shared ticket
alone supplies only the common row and profile for this application.
