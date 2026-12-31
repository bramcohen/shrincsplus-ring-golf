# A single Interior pair cap after the prefix sweep

Use the pair interface joint_of_rows in Uniform2752InteriorFoldRows
with the helpers and spill suppliers unchanged. In InteriorFold with
Uniform2752.HM1Balance.PrefixFactor open at 206efc3f4,

```lean
structure Pool where
  size : ℕ → ℕ
  d : ℕ
  hd : 0 < d
  M : ∀ b, Fin (size b) → Fin (size (b+1)) → ℕ
  src : ∀ b, Fin (size b) → ℕ
  depth : ℕ
  init : Fin (size 0) → ℕ

def Pool.cost (p : Pool) :=
  ∑ i, p.init i * hornerEval p.size p.d p.M p.src p.depth i

theorem Pool.pay (p : Pool) (X : ∀ b, Fin (p.size b) → ℚ)
    (top : ∀ i, X p.depth i ≤ p.src p.depth i)
    (step : ∀ b < p.depth, ∀ i, X b i ≤ (p.src b i : ℚ) +
      (∑ j, (p.M b i j : ℚ) * X (b+1) j) / p.d) :
    ∑ i, (p.init i : ℚ) * X 0 i ≤ (p.cost : ℚ)

theorem pair_pooled {ι : Type} (k : Fin 3) (q : ℕ) (A : Bucket q → Ticket → Prop)
    (groups : Finset ι) (sched : ι → Bucket q → Ticket → ℚ)
    (pos : ∀ g ∈ groups, ∀ a r, 0 ≤ sched g a r)
    (dom : ∀ a r, interiorD k q a r → A a r → 1 ≤ ∑ g ∈ groups, sched g a r)
    (p : ι → Pool) (ticks : ℚ)
    (paid : ∀ g ∈ groups, avg (fun a : Bucket q => avg (sched g a)) ≤
      ((p g).cost : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))
    (cap : W k q * ((∑ g ∈ groups, (p g).cost : ℕ) : ℚ) /
      ((16 * 2^k.val : ℚ)^q * 2^200) ≤ ticks) :
    W k q * prob q (fun a r => interiorD k q a r ∧ A a r) ≤ ticks
```

Within a group use the summed schedules of all cases with the given
pair of exit endpoints. The local payment proof must bound that
average by the dot of the initial weights with X 0 divided by the
common scale, with X the rational unrounded prefix sum described in
InteriorPool2752. Apply Pool.pay by multiplying pool_upper with each
nonnegative initial weight and summing. This yields paid.

The cover gives an indicator bound on every draw, using positivity off
the event. Average first over the ticket then the bucket, commuting
the finite group sum through both averages. Apply paid, multiply by
W ≥ 0, combine all numerators over the common denominator, and use cap.
In particular cap is a single comparison per pair. Neither the case
price table nor separate ceiling ticks are inputs.
