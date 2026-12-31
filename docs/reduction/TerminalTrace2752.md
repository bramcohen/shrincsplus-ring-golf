# Replacing all charged Terminal checkpoints

The [product endpoint](TerminalMenu2752.md) alone is insufficient for
a price comparison. SixTransfer.price reads intermediate W values via
countStage at 7−(b+1). Equal endpoints do not imply equal traces. Use
the following replacement in Reuse.Later.Six at b76b712d6.

```lean
def menuTrace (u q : ℕ) (F : CountFee) : Counter
  | 0 => F
  | m+1 => menuApply u (6-m) q (menuTrace u q F m)

theorem trace_le {q : ℕ} {i : Fin 3} {W : Counter} {P : Marked → ℕ}
    (ok : TaggedOK q i W P) (m : ℕ) (hm : m ≤ 6) :
    Vle (menuTrace (Event.width i) q (W 0) m) (W m)

theorem trace_width {t : Fin 28} {H : Thresholds} {i : Fin 3}
    {W : Counter} {P : Marked → ℕ} {v : Fin 8 → ℕ}
    (ok : TaggedOK.WidthBound t H i W P v) :
    TaggedOK.WidthBound t H i
      (menuTrace (Event.width i) (t.val+1) (W 0)) P v
```

Each trace step is legal by menu_iff applied to reflexivity. Thus
TaggedOK carries across with exactly the old seed, immediate payment
and load bounds. For trace_le induct on m. At zero use reflexivity.
The old step at m < 6 remains valid with the smaller input by
step_mono_left and the induction hypothesis. By menu_iff this places
the next computed vector below W (m+1).

For any traces X and W with Vle (X m) (W m) for m ≤ 6, lineCost
at the corresponding index is monotone by expanding dot and both
finite sums. Inactive terms vanish on both sides and all multipliers
are naturals. This proves countStage monotone because 7−(b+1) ≤ 6,
and countRoot monotone at index 6. Compare price by cases. At p = 7
sum the root inequalities with nonnegative binomial weights. At p = 0
the expression is unchanged. Else apply the stage inequality. All
denominators cast from naturals are nonnegative, sufficient for weak
order even when zero. Scaling preserves the comparison by Load.capPos,
the nonnegativity of Load.commonPrice from its definition and 10⁶ ≥ 0.
Apply transitivity with each of the eight original bounds. This
produces trace_width, so TaggedOK.bill accepts all three computed
traces at unchanged caps, with no coarsening or μG charge.
