import RootPrefixSplit
import Extensions
import FinePrefix
import FocusCap
import Mathlib.Algebra.Polynomial.Roots
import NetCap
import PrefixCap
import SmallWindow
import TwinSlots
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open _root_.Short2755.Primary.Grid.Join.Measure
open Distinct ShrincsGolfCandidate.CodeW HighTail
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem headroom (w : Row) (hw : w ∈ tightTable) :
    RootInactive.room w + scale * Cap.U w ≤ 1/2 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem high (w : Row) (hw : w ∈ tightTable) (a : Bad)
    {c : ℚ} (hc : 1 ≤ c) (test : Bands.checks c) (lim : c*(323/1000) ≤ 1) :
    (draw a).ev (fun j => single ((draw a).wt j)
      (fun n => hits (HighTail.excess (cls j)) n []) (2^40+w.cap) 0) ≤ Cap.U w := by
  have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
  have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
  have nn : 0 ≤ Cap.U w := by
    have t := (Net.room w hw).1
    unfold Net.high at t
    have ha : 0 < acc := by decide +kernel
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left t (by positivity)) ha
  have b := (Bands.combined w hw a).trans (Bands.budget w hw)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ c)).trans ?_)
  · unfold HighTail.mix Law.ev
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    dsimp only
    rw [mul_left_comm c]
    by_cases mem : j ∈ live a
    · have e : (draw a).wt j = rate (weight a) (cls j) := if_pos mem
      rw [e,←Bands.scaleSingle _ c]
      have safe := (control hl hu (cls j)).1
      exact mul_le_mul_of_nonneg_left (HighTail.monotone safe.lo (safe.hi.trans (by norm_num))
        (Bands.sufficient hc test _) _ _) safe.lo
    · have e : (draw a).wt j = 0 := if_neg mem
      rw [e,zero_mul,zero_mul]
  · rw [←mul_assoc]
    exact mul_le_of_le_one_left nn lim

theorem completeFrom {K : Type} [Fintype K] (ν : Law K) (a : K → Bad)
    (w : Row) (hw : w ∈ tightTable) (num : RootInactive.both w id ≤ RootInactive.room w)
    (k : K)
    (hi : (draw (a k)).ev (fun j => single ((draw (a k)).wt j)
      (fun n => hits (HighTail.excess (cls j)) n []) (2^40+w.cap) 0) ≤ Cap.U w) :
    average (a k) (2^40+w.cap) ≤ 1/2/scale := by
  have lo := (CountCert.atKey (layout ν a) w hw id (fun _ e => e) k).trans num
  rw [le_div_iff₀ scale_pos,mul_comm]
  refine le_trans ?_ ((add_le_add lo (mul_le_mul_of_nonneg_left hi scale_pos.le)).trans
    (headroom w hw))
  unfold average Law.ev Distinct.total
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  dsimp only
  rw [←mul_assoc,←mul_assoc]
  have t := priceAt (a k) j (2^40+w.cap) 0
  change _ ≤ single (rate (weight (a k)) (cls j))
    (if j ∈ live (a k) then pay id (cls j) else fun _ => 0) _ _ + _
  by_cases mem : j ∈ live (a k)
  · have e : (draw (a k)).wt j = rate (weight (a k)) (cls j) := if_pos mem
    rw [e] at t ⊢
    exact t
  · rw [if_neg mem,Distinct.empty]
    rw [if_neg mem,Distinct.empty] at t
    exact t

theorem complete {K : Type} [Fintype K] (ν : Law K) (a : K → Bad)
    (w : Row) (hw : w ∈ tightTable) (num : RootInactive.both w id ≤ RootInactive.room w)
    {c : ℚ} (hc : 1 ≤ c) (test : Bands.checks c) (lim : c*(323/1000) ≤ 1) (k : K) :
    average (a k) (2^40+w.cap) ≤ 1/2/scale := by
  exact completeFrom ν a w hw num k (high w hw (a k) hc test lim)
#print axioms complete
end
end Short2755.Primary.RootGame.PrefixMean
