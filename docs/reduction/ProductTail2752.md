# A common suffix for both Product widths

Fix a shared full survivor oracle L and rank bank E at load q.
The first width-independent scalar and detailed continuation is
block **5**. The first shared **radius** is one block earlier.
At block 4 the activation rate is 481/480 at width 16 but 993/992
at width 32. Sharing that entire block by equality would be unjustified.

Use Uniform2752ProductScalarFold with its opens, plus
Uniform2754.ChainDetailed.Product.CellCommon, Uniform2754.ChainCompact
and Uniform2752ProductScalarFold.

```lean
variable (L : Uniform2754.Small.Packed.Low) (q u v : Nat)

theorem shape_eq (b : Nat) (hb : 2 ≤ b) : shape u b = shape v b

theorem same_advance (b : Nat) (hb : 5 ≤ b) (T : Line) :
    advance L q u b T = advance L q v b T

theorem same_stack (d j : Nat) (hj : 5 ≤ j) :
    stack L q u d j = stack L q v d j

def radius (j : Nat) := radii L (stack L q u 11) u j

theorem same_radius (j : Nat) (hj : 4 ≤ j) :
    radius L q u j = radius L q v j

abbrev Quota := Nat → List (Nat × Nat × Nat)

theorem same_raw (A B : Quota) (j : Nat) (hj : 5 ≤ j) (s : Mix.State) :
    rawOffers q u (radius L q u) A j s =
    rawOffers q v (radius L q v) B j s

theorem same_step (A B : Quota) (E : EdgeBank) (j : Nat) (hj : 5 ≤ j)
    (s : Mix.State) (r : Nat) (V : Uniform2754.ChainDetailed.Page) :
    let X := offersOf q u (radius L q u) A E
    let Y := offersOf q v (radius L q v) B E
    StepHolds V j s r (X.payment j s) (X.items j s) ↔
      StepHolds V j s r (Y.payment j s) (Y.items j s)
```

For shape_eq both skips vanish. For same_advance both numerator
rates and denominator rates are one. The only remaining width
occurrences in yInt, yCommonDen are under shape. For same_stack
induct on d, generalizing j. At depth zero the seed is identical.
If the new date equals j use the induction equality at j+1 then
same_advance. Otherwise use it at j. For same_radius the read is
at j+1 and fullDenom depends only on shape. For same_raw expand
selectionNum. Both alphaOf values are (1,1), neither quota is
consulted and all discard payments use same_radius. Hence every
fold argument agrees. For same_step use same_raw and equality
of shapeOf. Guard sharing requires the same q-indexed fee bank,
which is independent of u in guardNumWith and guardDen. Thus use
one guard and one checked suffix for the two prefixes, even if
their entry lanes and quotas differ.

There are eighteen paired loads, 9 through 26. Across those loads
reuse 7 Σ(q+1) = 2,331 scalar cells at dates 5 through 11 and
7 Σ Σ_{k=0..8}(q−k+1) = 16,443 radius checks at dates 4 through
10. In the full supported scan each pair shares six 1,209-state
step pages and a 2,001-state guard. This removes 166,590 duplicate
state visits across all pairs. The count includes the guard, so
it must be adjusted before combining with [guard](ProductGuard2752.md)
compression. It is independent of sparse reachability. This change
costs zero μG on the shared inputs. No reduction time is inferred.
