import Uniform2754HighSourcePoint
import Uniform2754HighSourcePersist
import Uniform2754HighSourceActive
import Alias29ContactsPairAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable (k : Fin 3) {n : ℕ}

theorem ticketStep (a : Bucket n) (x : Ticket) (i : ℕ) (lo : 26 ≤ i) :
    (2045:ℚ)/2048 * Masks.ind (deepAt i k n a x) ≤
      avg (fun y => Masks.ind (deepAt i k (n+1) (more n a y) x)) := by
  by_cases h : deepAt i k n a x
  · have hi := h.2.1
    obtain ⟨z,good⟩ := persists k a x h
    let s := (Event.path k x).site i
    let t := source s (!((Event.path k x).dir i))
    have one : 1 ≤ avg (fun y => Masks.ind (deepAt i k (n+1) (more n a y) x) +
        Masks.ind ((Event.path k y).site i = s) +
        Masks.ind ((Event.path k y).site i = t) +
        Masks.ind ((Event.path k y).site (i+1) = z)) := by
      rw [← avgConst (A:=Ticket) 1]
      apply avgMono
      intro y
      have g : (Event.path k y).site i ≠ s → (Event.path k y).site i ≠ t →
          (Event.path k y).site (i+1) ≠ z → deepAt i k (n+1) (more n a y) x := good y
      unfold Masks.ind
      split_ifs <;> first | norm_num | contradiction
      all_goals exfalso; tauto
    rw [avgPlus,avgPlus,avgPlus] at one
    rw [show Masks.ind (deepAt i k n a x) = 1 from if_pos h]
    linarith only [one,pointAt k i (by omega) (by omega) s,pointAt k i (by omega) (by omega) t,
      pointAt k (i+1) (by omega) (by omega) z]
  rw [show Masks.ind (deepAt i k n a x) = 0 from if_neg h,mul_zero,←avgConst (A:=Ticket) 0]
  exact avgMono (fun y => by unfold Masks.ind; split <;> norm_num)

theorem occurrenceStep (n i : ℕ) (lo : 26 ≤ i) :
    occurrenceCost (deepAt i) k n ≤ 2048/2045 * occurrenceCost (deepAt i) k (n+1) := by
  suffices h : (2045:ℚ)/2048 * occurrenceCost (deepAt i) k n ≤
      occurrenceCost (deepAt i) k (n+1) by linarith only [h]
  unfold occurrenceCost
  rw [avgCongr (insertOne n),avgProd,←avgTimes]
  apply avgMono
  intro a
  change _ ≤ avg (fun y => Load.unitCap k * avg (fun x =>
    Masks.ind (deepAt i k (n+1) (more n a y) x)))
  rw [avgTimes,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [←avgTimes,swapAvg (fun y x => Masks.ind (deepAt i k (n+1) (more n a y) x))]
  exact avgMono (fun x => ticketStep k a x i lo)

theorem lateStep (n : ℕ) : after k n ≤ 2048/2045 * after k (n+1) := by
  rw [after,after,mul_sum]
  apply sum_le_sum
  intro i _
  split
  · simp
  exact occurrenceStep k n i.val (by omega)

theorem lateLift {e : ℕ} (h : n ≤ e) :
    after k n ≤ (2048/2045:ℚ)^(e-n) * after k e := by
  induction e,h using Nat.le_induction with
  | base => simp
  | succ e h ih =>
    refine ih.trans ?_
    rw [show e+1-n = e-n+1 by omega,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (lateStep k e) (by positivity)
#print axioms ticketStep
#print axioms lateLift
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
