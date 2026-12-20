import Uniform2754HighSourceOrderedEventOrdFrontStep
import Uniform2754HighSourceOrderedEventOrdBellmanBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem weight_mul {X : Type} [Fintype X] (K : X → Prop) (F : X → ℚ) (c : ℚ) :
    weight K (fun y => c * F y) = c * weight K F := by
  unfold weight avg
  rw [←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases h : K y <;> simp [h]

variable (k : Fin 3) (x : Ticket) (a : ℕ) (pat : Pat) (p : Fin 4) (V : Table)
  (H K : Ticket → Prop)

theorem front_day (hv : FrontRows k a pat p V) (hr : ranksOnly H) (hw : matchesPat x a H pat)
    (hk : logEvent k x H K a) (d : Fin 4) (ht : a+d.val < 46) :
    weight K (score k x a V (d.val+1)) ≤ frontFactor p d * weight K (score k x a V d.val) := by
  rw [←weight_mul]
  apply log_sum k x K (t := a+d.val)
  intro z hz
  rw [weight_mul,sublog_eq k x H K (logEvent.later k x H K hk (Nat.le_add_right a d.val)) hz]
  exact front_step k x a pat p V H z d hv hr hw ht

theorem charge_power (p d : Fin 4) :
    frontFactor p d * ((2046/2045 : ℚ)^min d.val p.val) =
      (2046/2045 : ℚ)^min (d.val+1) p.val := by
  unfold frontFactor
  split
  next h =>
    rw [min_eq_left (show d.val+1 ≤ p.val from h),
      min_eq_left (show d.val ≤ p.val from Nat.le_of_lt h),pow_succ,mul_comm]
  next h =>
    have he : p.val ≤ d.val := le_of_not_gt h
    rw [one_mul,min_eq_right he,min_eq_right (by omega : p.val ≤ d.val+1)]

theorem front_block (hv : FrontRows k a pat p V) (hr : ranksOnly H) (hw : matchesPat x a H pat)
    (hk : logEvent k x H K a) (ht : a+4 ≤ 46) :
    weight K (score k x a V 4) ≤ (2046/2045 : ℚ)^p.val * weight K (score k x a V 0) := by
  have aux : ∀ n ≤ 4, weight K (score k x a V n) ≤
      (2046/2045 : ℚ)^min n p.val * weight K (score k x a V 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      let d : Fin 4 := ⟨n,hn⟩
      apply (front_day k x a pat p V H K hv hr hw hk d (by change a+n < 46; omega)).trans
      apply (mul_le_mul_of_nonneg_left (ih (by omega))
        (le_trans zero_le_one (factor_ge p d))).trans
      rw [←mul_assoc,show n = d.val from rfl,charge_power]
  simpa only [min_eq_right p.isLt.le] using aux 4 le_rfl

#print axioms front_block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
