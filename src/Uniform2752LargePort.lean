import Uniform2752HeavyBillParts

/-!
# Six large-load inputs from physical comparisons and arithmetic

See docs/reduction/LargePort2752.md. The comparison proofs and price
certificates are explicit hypotheses on one common table. The live
predicate takes the zero-based index, the table takes the load.
-/
set_option autoImplicit false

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

/-- The live cutoff exceeds 45 at every width. Reindex only the part
strictly below 46. Load q is represented by i = q - 1. -/
theorem below_eq (p : Row) :
    below p = ∑ k : Fin 3, ∑ i ∈ Ico 28 45, p k (i+1) := by
  have cut : ∀ k : Fin 3, 46 ≤ edgeCut k := by decide +kernel
  have sub : Ico 28 45 ⊆ range 98 := by
    intro i hi
    have := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  unfold below
  refine sum_congr rfl fun k _ => ?_
  refine Eq.trans (sum_subset sub ?_).symm ?_
  · intro i _ hi
    apply if_neg
    rintro ⟨⟨lo, _⟩, high⟩
    exact hi (mem_Ico.mpr ⟨by omega, by omega⟩)
  · refine sum_congr rfl fun i hi => ?_
    have := mem_Ico.mp hi
    have hk := cut k
    exact if_pos ⟨⟨by omega, by omega⟩, by omega⟩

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

theorem split_price {v x y z lo hi t g : ℚ}
    (old : v + x ≤ t) (lower : lo ≤ x) (upper : y + z ≤ hi)
    (gain : g ≤ lo - hi) : v + (y + z) ≤ t - g := by
  linarith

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
