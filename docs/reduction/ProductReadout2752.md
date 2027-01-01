# Three detailed reads suffice for Product column comparison

Use the generated cell at q = i.val+1 and u = Event.width k. Keep its
scalar stack unchanged. For a proposed numerical page V use the same
weights and define the upper reads as follows.

```lean
def first (q u : Nat) := page (roundOffers (O q u)) (G q)
def readL (q u : Nat) (V : Page) :=
  LRootGe9 u q V (stack low q u 11 0)
def M (q u : Nat) (V : Page) :=
  ∑ j : Fin q, wRoot u q j * readL q u V j 0
def F (q : Nat) (k : Fin 3) (V : Page) :=
  ∑ j : Fin q, wRoot (Event.width k) q j *
    Reentry.Phi (aOf k) (bOf k) (readL q (Event.width k) V j) 0

theorem readout (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (lo : 2 ≤ i.val+1) (V : Page)
    (h : ∀ j : Fin (i.val+1), j.val < 8 → ∀ r : Nat, r = 0 ∨ r = 16 ∨ r = 17 →
      first (i.val+1) (Event.width k) 0 (rsRoot j) r ≤ V 0 (rsRoot j) r) :
    let A := cell k i hk lo
    let m := M (i.val+1) (Event.width k) V
    let f := F (i.val+1) k V
    A.meanRoot ≤ m ∧ A.feeRoot ≤ f ∧ A.diagRoot ≤ min (m/2) f
```

The generated CellTable uses LRootGe9 even for q ≤ 8. Its scalar
branch is identical on both sides. Below the cutoff multiply each
of the three inequalities by the nonnegative scRoot. For mean sum
the first with nonnegative wRoot. For fee combine lanes 16 and 17
with aOf and bOf before summing. Both coefficients are nonnegative.
Apply ProductSparse.diagonal and monotonicity of division by two and
minimum. The sparse comparison supplies h if each detailed root is
selected and its numerical continuation meets the listed local checks.

The factor u in wRoot cancels the inverse u in scRoot and the scalar
branch. Thus the numerical evaluator uses binomial probability times
(39/40)^(q−j−1) / 2^172 for detailed roots, and binomial probability
divided by 2^244 otherwise. The fee uses lane 16 for width 16 and
the 15/82, 67/82 combination for width 32.
