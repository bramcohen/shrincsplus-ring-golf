import Uniform2754LightFeeArrayLow

/-! UNTESTED. A single fee row handles every cold gap. Apply the
rounding tick once after the six low ranks and the common tail. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays
def base (F : FeeArrays) (q b s p D gap : ℕ) :=
  sumTo (F.low q b s D gap) (min 6 (s+p+1)) + F.high q b s p D

def fee (F : FeeArrays) (R q b s p D gap : ℕ) :=
  let v := F.base q b s p D gap
  v * R + if v = 0 then 0 else feeDen q

variable {F : FeeArrays} {q : ℕ} {d : Fin 4} {m : Mask} {r b s p y D : ℕ}

theorem Valid.base_eq (ok : F.Valid q d m r b s p y D) (hs : s+b ≤ q) (hd : p+D ≤ b)
    (gap : ℕ) : F.base q b s p D gap = coreBase q d m r b s p y D gap := by
  rw [base, lightSumTo_eq, coreBase_split, ok.high_eq]
  exact congrArg (· + _) (sum_congr rfl fun c hc => ok.low_eq hs hd gap c (mem_range.mp hc))

theorem Valid.fee_eq (ok : F.Valid q d m r b s p y D) (hs : s+b ≤ q) (hd : p+D ≤ b)
    (R gap : ℕ) : F.fee R q b s p D gap = coreFee R q d m r b s p y D gap := by
  simp only [fee, coreFee, ok.base_eq hs hd gap]

theorem Valid.feeUpper_eq {A t k : ℕ} {bit : Bool}
    (ok : F.Valid q d m r b s p (if bit then t else t-1) D)
    (hs : s+b ≤ q) (ht : t ≤ p) (hk : k ≤ D) (hot : t+k ≤ A)
    (cold : A+(p-t)+(D-k) ≤ b) (R : ℕ) :
    feeUpper R q d m r b s A p t bit D k = F.fee R q b s p D (b-A-(p-t)-(D-k)) := by
  have hd : p+D ≤ b := by omega
  rw [feeUpper_core hs ht hk hot cold hd, ok.fee_eq hs hd]

theorem Valid.eval_eq {A t k : ℕ} {bit : Bool}
    (ok : F.Valid q d m r b s p (if bit then t else t-1) D)
    (hs : s+b ≤ q) (ht : t ≤ p) (hk : k ≤ D) (hot : t+k ≤ A)
    (cold : A+(p-t)+(D-k) ≤ b) (R : ℕ) :
    evalJoinedFee R q d m r b s A p t bit D k = F.fee R q b s p D (b-A-(p-t)-(D-k)) := by
  rw [evalJoinedFee_eq]
  exact ok.feeUpper_eq hs ht hk hot cold R

#print axioms Valid.fee_eq
#print axioms Valid.feeUpper_eq
#print axioms Valid.eval_eq

/-- Raising the count of weight-eight steps can only increase
the sleep payment. No monotonicity of the bare table is required. -/
theorem sleep_mono (f : ℕ → ℕ) (n : ℕ) {k l : ℕ} (h : k ≤ l) (j : ℕ) :
    sleepy f n k j ≤ sleepy f n l j := by
  induction n generalizing k l j with
  | zero => exact le_rfl
  | succ n ih =>
    rw [sleepy, sleepy]
    have step : k-1 ≤ l-1 := Nat.sub_le_sub_right h 1
    have rate : (if k = 0 then 1 else 8 : ℕ) ≤ (if l = 0 then 1 else 8) := by
      split_ifs <;> omega
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih step j))
      (Nat.mul_le_mul rate (ih step (j+1)))

theorem core_gap_le (R q : ℕ) (d : Fin 4) (m : Mask) (r b s p y D : ℕ)
    {lo gap : ℕ} (h : lo ≤ gap) :
    coreFee R q d m r b s p y D gap ≤ coreFee R q d m r b s p y D lo := by
  have mono : coreBase q d m r b s p y D gap ≤ coreBase q d m r b s p y D lo := by
    unfold coreBase
    refine sum_le_sum fun c _ => ?_
    unfold coreRow
    refine sum_le_sum fun a _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    unfold laneCore
    split
    · exact le_rfl
    · exact Nat.mul_le_mul_right _ (sleep_mono _ _ (Nat.sub_le_sub_left h _) _)
  simp only [coreFee]
  refine Nat.add_le_add (Nat.mul_le_mul_right R mono) ?_
  split_ifs <;> omega

/-- A single lookup at the left endpoint covers a whole gap interval. -/
theorem Valid.gap_le (ok : F.Valid q d m r b s p y D) (hs : s+b ≤ q) (hd : p+D ≤ b)
    (R : ℕ) {lo gap : ℕ} (h : lo ≤ gap) :
    coreFee R q d m r b s p y D gap ≤ F.fee R q b s p D lo := by
  rw [ok.fee_eq hs hd]
  exact core_gap_le R q d m r b s p y D h

#print axioms Valid.gap_le
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
