# Persistent Chain registers and the two exact specializations

Retain the live count, flag and a persistent vector of age counts and
marks. Each arrival outcome depletes eligible cohorts before shifting,
and each thinning outcome writes a new first cohort. A source may
maximize over a *local* offer while holding this vector fixed. Erasing
a persistent coordinate at that maximum requires a separate comparison.
The following two identifications preserve each scalar, so their
increment over the existing invoices is exactly 0 μG. They make no
assumption of equal rates for different loads.

## Repair has five clock values

In HighSource.GapReceipt after Uniform2754ChainRepairGapAge define

```lean
def clockAge (t r : ℕ) := min 4 ((t-1)/4 - (r-1)/4)
def clockBase (c a : ℕ) := if 4 ≤ a ∨ (3 ≤ a ∧ 2 ≤ c) then 1 else 2
def clockOuter (c a : ℕ) :=
  if a < 3 then 8 else if a < 4 ∧ c = 0 then 4 else clockBase c a
def clockFee (c a : ℕ) (d : ℤ) :=
  let x := clockBase c a * priorFee d
  if d.natAbs ≥ 2 then min x (clockOuter c a) else x

theorem clock_next (t r : ℕ) (hr : 1 ≤ r) (ht : r ≤ t) :
    clockAge (t+1) r =
      min 4 (clockAge t r + if (t-1)%4 = 3 then 1 else 0)
theorem clock_price (t r : ℕ) (d : ℤ) (hr : 1 ≤ r) :
    tagFee t r d = clockFee ((t-1)%4) (clockAge t r) d
theorem clock_rate {n : ℕ} (i : ℕ) (U C : Finset (Fin n))
    (r : Fin n → ℕ) (d : Fin n → ℤ) (a : Fin n) (hr : 1 ≤ r a) :
    tagRate i U C r d a =
      if a ∈ C then 2 else if a ∈ U then 1 else
        (clockFee (i%4) (clockAge (i+1) (r a)) (d a) : ℚ)
```

Write T = floor((t−1)/4), R = floor((r−1)/4). For r positive,
4R < r ≤ 4R+4. The boundary j is 4T. Thus r ≤ j−8 iff R+3 ≤ T
and r ≤ j−12 iff R+4 ≤ T, even for truncated subtraction.
Both comparisons survive saturation at four. Substitute the two
equivalences in baseFee and outerFee and then tagFee. For next,
T increments exactly at phase three and T ≥ R. Split on the phase
test and use omega after unfolding clockAge. A fresh release starts
at zero. By induction the clock supplies every subsequent tagRate.
Apply prod_congr inside priceTags with positive release dates on
the relevant support. Keep the original release time in release and
the exceptional r=t branch of tagFees. For instance t=2 and r=1,2
have the same clock but different equality tests. This compression
applies to pricing only.

## Warm fine lane is literally Rim's pairedStep

Use the namespace and imports of Uniform2754ChainWarmProofForward.
No dependency on a pending WarmProduct build is needed.

```lean
theorem push_rim (u k q : ℕ) (A : PairCharges) (K : PolicyRow)
    (p : ℕ) (s : Marked) (V : Row → ℚ) :
    push u k q A K p (fun g => g (.inl s)) V =
      pairedStep s q k (current u (index p))
        (A (index p) ∅ s.base.lit)
        (fun j n t c z => V (chooseRow K p (s.step j n t c z)))

theorem key_sound (s : Marked) (q n t c j z : ℕ)
    (hs : Sound s q) (hr : Reach s q n t c) (hj : j ≤ s.base.lit+n)
    (hz : z ≤ 1) (top : j = s.base.lit+n → z = 0) :
    Sound ((compress s n t c).next j z) q
```

Unfold push, rank and arrive at a point. The outer planned sum takes
t from cohort two with c marked hits, then draws from cohort three
and the free population. The guard n < k and the j range agree on
both sides. Key.next writes (live+n−j, one, two−t) and marks
(z, markOne, markTwo−c), definitionally Marked.step. Hence rfl
after unfolding, and successor followed by Sound.advance proves
the second statement. The physical bridge is nextMarks on nonzero
transitions. The top premise matters for the marked lane when no one
diverges. A loose row still uses fallback and the supplied K.

By WarmProduct, replace every fine row of the seven-block product
with this pairedStep. Nothing changes at its seed, loose rows or
final eval. Terminal countRun instead takes its own maximum over
local windows after selecting a fixed entry. Only when a continuation
factors through its recorded exit can that maximum forget ages.
The two-state counterexample of different seed prices at identical
live counts still applies. Late's Block.succ is arbitrary in
Uniform2754LateBlockFold. It needs an instantiation or an independent
transport check before using this register.
