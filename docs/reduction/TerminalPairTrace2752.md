# The two-row evaluator preserves the entire Terminal bill

Combine [TerminalTwo](TerminalTwo2752.md) at 7bca73955 with
[TerminalTrace](TerminalTrace2752.md) at 91e4dc739. In
Reuse.Later.Six open Paired.Duty.RefinedGate and define

```lean
def pairStep (u b q : ℕ) (F : CountFee) : CountFee := fun h k =>
  if k ≤ q then
    let first := countRun u b q F h (peakWindow q k (min 1 (q-k)))
    if q ≤ k+1 then first else
      max first (countRun u b q F h (peakWindow q k (min 2 (q-k))))
  else 0

def pairTrace (u q : ℕ) (F : CountFee) : Counter
  | 0 => F
  | m+1 => pairStep u (6-m) q (pairTrace u q F m)

theorem pairStep_eq (u b q : ℕ) (F : CountFee) (hu : 2 ≤ u) :
    pairStep u b q F = menuApply u b q F

theorem pairTrace_eq (u q : ℕ) (F : CountFee) (hu : 2 ≤ u) :
    pairTrace u q F = menuTrace u q F

theorem pair_width {t : Fin 28} {H : Thresholds} {i : Fin 3}
    {W : Counter} {P : Marked → ℕ} {v : Fin 8 → ℕ}
    (ok : TaggedOK.WidthBound t H i W P v) :
    TaggedOK.WidthBound t H i
      (pairTrace (Event.width i) (t.val+1) (W 0)) P v
```

First prove TaggedCount equivalent to the pointwise upper bound
on pairStep. For k ≤ q use tagged_two and three_hs. When q ≤ k+1
both indices equal q−k and max is idempotent. For k > q the value
zero is below every natural and imposes no new constraint. For
pairStep_eq specialize this equivalence and menu_iff to each of
the two vectors as the upper bound, using reflexivity on one side
and antisymmetry pointwise. Induction on m gives pairTrace_eq.
The three widths exceed one by finite enumeration. Substitute the
trace identity in trace_width to conclude pair_width.

For an explicit matrix specification unfold pairStep at k ≤ q and
rewrite each countRun by countRun_rateRow. At q−k ≤ 1 the two
matrix rows coincide. Thus the evaluator uses exactly 4q row
evaluations per block for q ≥ 1, with both flags included, and zero
extra μG. The bound counts the entries of a materialized vector.
Calling a recursive function at the same entry multiple times can
repeat the work. Cache each intermediate vector in a numerical run.
