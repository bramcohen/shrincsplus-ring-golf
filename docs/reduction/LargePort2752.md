# Porting the six large-load certificates at 2,752 bytes

**Proposed Lean at `e81e33909`.** The target is
[HeavyBillParts.hH1_of_inputs](../../src/Uniform2752HeavyBillParts.lean),
with the same six arguments as
[security_inputs_bands](../../src/Uniform2752SecurityInputsBands.lean).
Use the true regular probability and take the outer predicate to
be True throughout. This makes the other six premises immediate.
The terms below are unbuilt. They separate what a finite table
checker must show from what still needs a probability proof.
In particular, constructing `Prices` alone proves no bound.

## 1. Common definitions

Read the Lean blocks in order. The live test uses **i**, each price
uses **q = i+1**. Costs are in ticks throughout.
[LargeCut](../../src/Uniform2752LargeCut.lean) supplies the live
test, probability and weight. Use the same classical decisions as
[LargeSweep](../../src/Uniform2752LargeSweep.lean).

```lean
import Uniform2752HeavyBillParts

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace LargePort

def rp (k : Fin 3) (q : ℕ) : ℚ :=
  prob q (fun a r => Event.regular k a r)

def keepAll (_ : Fin 3) (q : ℕ) (_ : Bucket q) (_ : Ticket) : Prop := True

abbrev Row := Fin 3 → ℕ → ℚ

def W (k : Fin 3) (q : ℕ) : ℚ := 2^20 * 10^6 * weightW k q

theorem W_nonneg (k : Fin 3) (q : ℕ) : 0 ≤ W k q := by
  unfold W
  have := weightW_nonneg k q
  positivity

def mass (J : Finset ℕ) (k : Fin 3) (q : ℕ) : ℚ :=
  ∑ j ∈ J, prob q (deepAt j k q)

def above (p : Row) (k : Fin 3) : ℚ :=
  ∑ i ∈ range 98, if live k i ∧ 46 ≤ i+1 then p k (i+1) else 0

def below (p : Row) : ℚ :=
  ∑ k : Fin 3, ∑ i ∈ range 98,
    if live k i ∧ i+1 < 46 then p k (i+1) else 0

structure Prices where
  regular : Row
  early : Row
  middle : Row
  spill : Row
  sw : Row
  firstTicks : Row
  midTicks : Row
  lastTicks : Fin 3 → ℕ → ℕ → Fin 9 → ℕ

def last (p : Prices) (k : Fin 3) (q j : ℕ) : ℚ :=
  ∑ b : Fin 9, (p.lastTicks k q j b : ℚ)

def tailRow (p : Prices) (k : Fin 3) (q : ℕ) : ℚ :=
  ∑ j ∈ Ico 36 44, last p k q j
```

The first four fields are probability bounds. The next three are
integer prices embedded in ℚ, so the interface only asks for a
rational inequality. The final field stores nine integer prices per
triple. Values outside the masks are immaterial.

## 2. Missing suppliers

```lean
structure Physical (p : Prices) : Prop where
  sweep : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
    rp k (i+1) ≤ p.regular k (i+1)
  first : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    mass (range 26) k (i+1) ≤ p.early k (i+1)
  mid : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    mass (Ico 26 36) k (i+1) ≤ p.middle k (i+1) + p.spill k (i+1)
  finalDate : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤
      last p k (i+1) j

structure Arithmetic (p : Prices) : Prop where
  sweep : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
    W k (i+1) * p.regular k (i+1) ≤ p.sw k (i+1)
  first : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * p.early k (i+1) ≤ p.firstTicks k (i+1)
  mid : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * p.middle k (i+1) ≤ p.midTicks k (i+1)
  sw16 : above p.sw 0 ≤ 1199707
  sw32 : above p.sw 1 ≤ 4037459
  sw64 : above p.sw 2 ≤ 47150
  firstSum : below p.firstTicks ≤ 388974387
  midSum : below p.midTicks ≤ 9256927
  spillSum : below (fun k q => W k q * p.spill k q) ≤ 21242
  finalSum : below (tailRow p) ≤ 114961936
```

For one common p, use these obligations to split the work.

* **Sweep.** For [LargePhysical §2](LargePhysical2752.md#2-sweep)
  take regular to be R⁺, including the exceptional term. Prove
  `Physical.sweep` for the entire regular event. The supplier
  for `Arithmetic.sweep` may clear denominators against the checked
  upper endpoint for each of 78 rows. Use the same endpoint price
  at both ends of each exit interval. Sum 23, 27 and 28 integer
  rows respectively. There is no multiplicity for dates.
* **First and Middle.** Use [LargePhysical §§3–4](LargePhysical2752.md)
  for the schedule on T and the price of its complement. Use
  early = F₀ + S₀, middle = F₁, spill = S₁. Both physical
  inequalities apply to unrestricted sums. At width 32, load 29,
  the two shorter exit intervals must occur in **both** F terms.
  Retain the middle increments. For the numerical proof see
  [LargeSums §4](LargeSums2752.md#4-two-unrestricted-sums-below-46).
  One can take the original first and middle tick tables, reducing
  just this pair by 1518252 and 29459 respectively. Prove the
  revised row inequalities before summing. The first total is
  390492639 − 1518252 and the middle total is 9286386 − 29459.
  The latter excludes S₁. The rational spill term includes q/512
  on the 13-center contribution. Round just its **whole sum** up.
* **Final.** For [LargePhysical §5](LargePhysical2752.md#5-from-histories-to-the-last-eight-dates)
  use stop 40 for j < 40 and stop 44 thereafter. Keep the center
  coordinate and the loss correction at the matching cutoff.
  Map b to label b.val+3. At stop 44 group sizes by min(size,11)
  before each ceiling. Prove the comparison to the sum of nine
  prices at each of 408 triples. The statement deliberately avoids
  requiring one physical inequality per label. The 3672 integers
  sum to 114961731 + 205 by [DeepFinal](DeepFinal.md). A price
  that includes occurrenceCost already includes one unitCap.

The arithmetic supplier should expand the same W as
[LargeSums §2](LargeSums2752.md#2-support-and-normalization).
The [replay](scripts/LargeSums2752.py) checks numerical evidence
outside Lean. It supplies neither structure as a proof term.

At the changed pair the following term converts the directed
endpoints to the two revised row bounds. Work in weighted ticks.
Here v is the unchanged part, x the old interval, y and z the new
intervals. Take t to be the old integer price cast to ℚ and g the
corresponding integer saving cast to ℚ. Apply this to the computed
majorant before comparing with the physical charge.

```lean
theorem split_price {v x y z lo hi t g : ℚ}
    (old : v + x ≤ t) (lower : lo ≤ x) (upper : y + z ≤ hi)
    (gain : g ≤ lo - hi) : v + (y + z) ≤ t - g := by
  linarith
```

## 3. Proposed terms for the six inputs

```lean
theorem below_mono {x y : Row}
    (h : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      x k (i+1) ≤ y k (i+1)) : below x ≤ below y := by
  unfold below
  refine sum_le_sum fun k _ => sum_le_sum fun i hi => ?_
  split_ifs with e
  · exact h k i hi e.1 e.2
  · exact le_rfl

theorem below_add (x y : Row) :
    below (fun k q => x k q + y k q) = below x + below y := by
  unfold below
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

variable {p : Prices} (ph : Physical p) (ar : Arithmetic p)
include ph ar

theorem sweep_le (k : Fin 3) : sweepSum rp k ≤ above p.sw k := by
  unfold sweepSum above
  refine sum_le_sum fun i hi => ?_
  split_ifs with e
  · exact (mul_le_mul_of_nonneg_left (ph.sweep k i hi e.1 e.2)
      (W_nonneg k (i+1))).trans (ar.sweep k i hi e.1 e.2)
  · exact le_rfl

theorem h16 : sweepSum rp 0 ≤ 1199707 :=
  (sweep_le ph ar 0).trans ar.sw16

theorem h32 : sweepSum rp 1 ≤ 4037459 :=
  (sweep_le ph ar 1).trans ar.sw32

theorem h64 : sweepSum rp 2 ≤ 47150 :=
  (sweep_le ph ar 2).trans ar.sw64

theorem rest : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) *
      ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ keepAll k (i+1) a r)
    else 0) ≤ 390189042 := by
  simp only [keepAll, and_true]
  change below (fun k q => W k q * mass (range 26) k q) ≤ 390189042
  refine le_trans ?_ (ar.firstSum.trans (by norm_num : (388974387 : ℚ) ≤ 390189042))
  refine below_mono fun k i hi hl hq => ?_
  exact (mul_le_mul_of_nonneg_left (ph.first k i hi hl hq)
    (W_nonneg k (i+1))).trans (ar.first k i hi hl hq)

theorem hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) *
      ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ keepAll k (i+1) a r)
    else 0) ≤ 9286386 := by
  simp only [keepAll, and_true]
  change below (fun k q => W k q * mass (Ico 26 36) k q) ≤ 9286386
  let s : Row := fun k q => W k q * p.spill k q
  refine le_trans (show _ ≤ below (fun k q => p.midTicks k q + s k q) from ?_) ?_
  · refine below_mono fun k i hi hl hq => ?_
    have h := mul_le_mul_of_nonneg_left (ph.mid k i hi hl hq) (W_nonneg k (i+1))
    rw [mul_add] at h
    exact h.trans (add_le_add (ar.mid k i hi hl hq) le_rfl)
  · rw [below_add p.midTicks s]
    exact (add_le_add ar.midSum ar.spillSum).trans (by norm_num)

theorem hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
    else 0) ≤ 114961936 := by
  change below (fun k q => W k q * mass (Ico 36 44) k q) ≤ 114961936
  refine le_trans ?_ ar.finalSum
  refine below_mono fun k i hi hl hq => ?_
  unfold mass tailRow
  rw [Finset.mul_sum]
  exact sum_le_sum (ph.finalDate k i hi hl hq)
```

## 4. Assemble the heavy bill

```lean
theorem heavy : 10^6 * largeBill coreHeavy ≤ 71358/100 := by
  refine HeavyBillParts.hH1_of_inputs rp (fun _ _ _ _ => le_rfl)
    (h16 ph ar) (h32 ph ar) (h64 ph ar) keepAll
    (fun _ _ _ _ => ∅) (fun _ _ _ _ => ∅)
    (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ => ∅)
    ?_ ?_ ?_ ?_ (fun _ _ _ _ h => (h trivial).elim)
    (rest ph ar) (hm ph ar) (hf ph ar)
  all_goals
    intros
    rw [Finset.card_empty, Nat.cast_zero]
    positivity

end LargePort
end
end Short2755.Primary.RootGame.Alias29.Reentry
```

The existing theorem adds its own 303597 allowance when forming
the first row. The internal spill in §2 must already be included
in the unrestricted bounds. This port targets the existing
71358/100 statement. It makes no use of the optional tighter
invoice in [LargeSums §6](LargeSums2752.md#6-consequence-for-the-heavy-bill).

For a build, check the six projections and `LargePort.heavy` first
with explicit ph and ar. A closed result still needs a particular
p with **both** proofs. Replacing a total by a table lookup without
proving the row comparison would leave that step open.
