import Uniform2754HighSourceOrderedEventOrdForestTailSites
import Uniform2754HighSourceOrderedEventOrdLineSliceK3

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
noncomputable section
set_option maxHeartbeats 1200000

open Finset
theorem gas_raise {a b : Site → ℝ} {u : ℝ} (At : Finset Coord)
    (hu : 0 ≤ u) (hu' : u ≤ 2*(gasU : ℝ))
    (ha : ∀ z, 0 ≤ a z) (hab : ∀ z, 2*a z ≤ b z) :
    gasZ u 6 a At nxtRS ≤ gasZ gasU 6 b At nxtRS := by
  unfold gasZ
  apply sum_le_sum
  intro S _
  cases ht : nxtRS S with
  | none => exact le_rfl
  | some l =>
    have hl := (nxtRS_eq_some.mp ht).1
    have hf : ¬ IsFull S := by intro hh; rw [runsOf_of_full hh] at hl; cases hl
    have hr : l.length ≤ S.card := by
      rw [← runsOf_sum hf hl]
      exact runs_length_le_sum hf hl
    have h0 : 0 ≤ (gasU:ℝ) := by norm_num [gasU]
    have hv := prod_le_prod (s:=S) (f:=fun z => 2*a z) (g:=b)
      (fun z _ => mul_nonneg (by norm_num) (ha z)) (fun z _ => hab z)
    rw [prod_mul_distrib,prod_const] at hv
    simp only [gasWt]
    refine mul_le_mul_of_nonneg_right ?_ (by unfold xiW; positivity)
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' l.length)
      (prod_nonneg fun z _ => ha z)) ?_
    rw [mul_pow,mul_comm (2^l.length : ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hv) (pow_nonneg h0 _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr)
      (prod_nonneg fun z _ => ha z)

#print axioms gas_raise

variable (h : Bool)
local notation "b" => Rows.bits (rows h)

theorem tail_empty_gas (i : Fin 4) (s : Coord) (x : Site → Coord)
    (kidsR : Finset Site) (At : Finset Coord)
    (hx : ∀ z, cc z - s = -2*x z)
    (hk : ∀ z ∈ kidsR, cc z - s ∈ Date.pair (2*parentCC h (i.val+42)-2))
    (hw : ∀ y ∈ At, y - s ∈ window (winCC h (i.val+42)+1023) 4)
    {u k : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 17256/100000) (hk0 : 0 ≤ k) (hk3 : k ≤ 3) :
    gasGam u 6 k (1+Forest.bb param (i.val+42))
      (fun z => Forest.orph param b (i.val+42) (x z)) kidsR At nxtRS ≤
      10000000021/10000000000 := by
  have hc := gasGam_tail h i s x kidsR At hx hk hw
  have hp : (tailGamma h i.val : ℝ) ≤ 1000000002100 := by
    exact_mod_cast tailGamma_cap h i.val (by omega)
  refine le_trans ?_ (hc.trans (show (tailGamma h i.val : ℝ) / G ≤ 10000000021/10000000000
    by norm_num [G]; linarith))
  have ho (z : Site) := (late_orphan_bounds h i.val (by omega) (x z)).1
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums (i.val+42)).2
  apply gas_raise At hu (by norm_num [gasU]; linarith)
    (siteAct_nonneg hk0 hb ho _ _)
  intro z
  have hm := mul_le_mul_of_nonneg_left hk3 (mul_nonneg (ho z) hb)
  unfold siteAct
  split_ifs <;> linarith

theorem four_gases {g : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ g i)
    (hcap : ∀ i, g i ≤ 10000000021/10000000000) :
    (∏ i, g i) - 1 ≤ 85/10000000000 := by
  have p := prod_le_prod (s:=univ) (fun i _ => h0 i) (fun i _ => hcap i)
  rw [prod_const,card_univ,Fintype.card_fin] at p
  linarith

#print axioms tail_empty_gas
#print axioms four_gases
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
