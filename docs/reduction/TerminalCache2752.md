# Two materialized columns per Terminal step

[PairTrace](TerminalPairTrace2752.md) at ba42f8218 computes the
right function but a nested call can recompute its input vector.
Materialize the two flags at every k in range (q+1). Work in
Reuse.Later.Six.

```lean
abbrev FeeCache := List (ℕ × ℕ)

def fillFees (q : ℕ) (V : CountFee) : FeeCache :=
  (List.range (q+1)).map fun k => (V false k, V true k)

def readFees (L : FeeCache) : CountFee := fun h k =>
  let pair := L.getD k (0,0)
  if h then pair.2 else pair.1

def cacheStep (u b q : ℕ) (F : CountFee) : CountFee :=
  readFees (fillFees q (pairStep u b q F))

def cacheTrace (u q : ℕ) (F : CountFee) : Counter
  | 0 => F
  | m+1 => cacheStep u (6-m) q (cacheTrace u q F m)

theorem cacheStep_eq (u b q : ℕ) (F : CountFee) :
    cacheStep u b q F = pairStep u b q F

theorem cacheTrace_eq (u q : ℕ) (F : CountFee) :
    cacheTrace u q F = pairTrace u q F

theorem cache_width {t : Fin 28} {H : Thresholds} {i : Fin 3}
    {W : Counter} {P : Marked → ℕ} {v : Fin 8 → ℕ}
    (ok : TaggedOK.WidthBound t H i W P v) :
    TaggedOK.WidthBound t H i
      (cacheTrace (Event.width i) (t.val+1) (W 0)) P v
```

For cacheStep_eq apply function extensionality to h and k. If k ≤ q
the list lookup is in bounds by length_map and length_range. The
corresponding element of range is k itself. Substitute the pair and
split h. Otherwise the lookup is the default (0,0) by the same length
calculation. Both components agree with pairStep because its outer
guard fails. The seed is deliberately left untouched, since it need
not vanish outside the stored range. By induction on m, rewrite
cacheStep_eq and the previous trace equality. Substitute the result
in pair_width. This is exact at zero extra μG.

The list representation gives an explicit boundary at which to
checkpoint by a value equality. Each list has 2(q+1) scalar entries.
No reduction strategy or automatic kernel sharing is assumed.
