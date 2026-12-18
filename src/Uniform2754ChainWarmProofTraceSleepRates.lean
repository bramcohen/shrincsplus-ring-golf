import Uniform2754ChainWarmProofTraceSleepShift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Assignment

open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic (denominator denominator_pos)
open PhysicalSum.ChainRim.Temperature (atRates rootAt lowAt mediumAt hotAt)

def initial (c j : ℕ) :=
  if 6 ≤ c then (if j=0 then denominator 0 else 0) else PhysicalSum.ChainRim.nums c j

def step (v : ℕ) (f : ℕ → ℕ) (j : ℕ) := 2048 * f j + v * f (j+1)

def advance (v : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | n+1 => step v (advance v f n)

def readings (l m t c : ℕ) :=
  advance 8 (advance 4 (advance 1 (initial c) l) m) t

def denom (l m t : ℕ) := (denominator 0:ℚ)*2048^(l+m+t)

theorem stepEq (f : ℕ → ℕ) (j v : ℕ) (d : ℚ) :
    ((step v f j:ℕ):ℚ) / (d * 2048) =
      (f j:ℚ)/d + (v:ℚ) * ((f (j+1):ℚ)/d)/2048 := by
  unfold step
  push_cast
  ring

theorem readingEq (l m t c j : ℕ) :
    atRates l m t c j = (readings l m t c j:ℚ)/denom l m t := by
  induction t generalizing j with
  | succ t ih =>
    rw [hotAt,ih j,ih (j+1)]
    rw [show denom l m (t+1) = denom l m t * 2048 by simp [denom,←Nat.add_assoc,pow_succ,mul_assoc]]
    unfold readings
    simp only [advance, stepEq]
    push_cast
    ring
  | zero =>
    induction m generalizing j with
    | succ m ih =>
      rw [mediumAt,ih j,ih (j+1)]
      rw [show denom l (m+1) 0 = denom l m 0 * 2048 by simp [denom,←Nat.add_assoc,pow_succ,mul_assoc]]
      simp only [readings,advance,stepEq]
      push_cast
      ring
    | zero =>
      induction l generalizing j with
      | succ l ih =>
        rw [lowAt,ih j,ih (j+1)]
        rw [show denom (l+1) 0 0 = denom l 0 0 * 2048 by simp [denom,←Nat.add_assoc,pow_succ,mul_assoc]]
        simp only [readings,advance,stepEq,Nat.cast_one,one_mul]
      | zero =>
        have hn : (denominator 0:ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast denominator_pos 0)
        rw [rootAt]
        by_cases hc : 6 ≤ c
        · by_cases hj : j=0 <;>
            simp [readings,advance,initial,PhysicalSum.ChainRim.price,hc,pulse0,hj,denom,hn]
        simp [readings,advance,initial,PhysicalSum.ChainRim.price,hc,denom]

#print axioms readingEq
