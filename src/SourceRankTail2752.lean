import SourceTariffDigit2752
import RetainFeeBase2752

/-! SourceLean2752.md, A single central coefficient for the entire Walk tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset Polynomial
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
open RetainPacked2752 (descend)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
noncomputable section

open RetainPacked2752 (basePrice)

def pulseBase : ℕ := (1020*32400^2)^79

def lowRank (P : Prices) : Prices := fun v j => if j < 6 then P v j else 0

def rankTail (on : ℕ) (P : Prices) (v : ℕ) :=
  RetainPacked2752.add (fun j => if j < 6 then 0 else P v j) (on+1)

theorem sleepPulse (ledger : List (List ℕ)) (j : ℕ) (hj : 6 ≤ j) (n k y : ℕ) :
    sleepy (basePrice ledger j) n k y = 2048^n * (if y = 0 then pulseBase else 0) := by
  induction n generalizing k y with
  | zero => simp [sleepy, basePrice, hj, pulseBase]
  | succ n ih =>
    rw [sleepy, ih, ih]
    simp only [Nat.succ_ne_zero, if_false, mul_zero, add_zero, pow_succ', mul_assoc]

theorem splitRank (ledger : List (List ℕ)) (on n k y : ℕ) (P : Prices) (v : ℕ) :
    (∑ j ∈ range (on+1), P v j * 2048^j *
      sleepy (basePrice ledger j) (n+(on-j)) (k+(on-j)) y) =
    (∑ j ∈ range (on+1), lowRank P v j * 2048^j *
      sleepy (basePrice ledger j) (n+(on-j)) (k+(on-j)) y) +
    rankTail on P v * (2048^(n+on) * (if y=0 then pulseBase else 0)) := by
  rw [rankTail, add_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : j < 6
  · simp [lowRank, h]
  · simp only [lowRank, if_neg h, zero_mul, zero_add, sleepPulse ledger j (by omega)]
    have he : 2048^j * 2048^(n+(on-j)) = (2048:ℕ)^(n+on) := by
      rw [mem_range] at hj
      rw [← pow_add, show j+(n+(on-j)) = n+on by omega]
    rw [← he]
    simp only [mul_assoc]

theorem readZero (n : ℕ) (f : ℕ → ℕ) : readSeries n f 0 = f 0 := by
  rw [readSeries, add_eq, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

#print axioms sleepPulse
#print axioms splitRank
#print axioms readZero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
