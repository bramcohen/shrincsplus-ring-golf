import Uniform2754HighSourceOrderedEventOrdPinRate
import Uniform2754HighSourceOrderedEventOrdPinMarks

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (h : Bool) (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

local notation "chainD" => ForestMoment.extend (ForestMoment.base h path)
local notation "feeB" => (fun t => 1+(B t:ℝ))

theorem feeB_pos (t : ℕ) : 0 < feeB t :=
  add_pos_of_pos_of_nonneg zero_lt_one (by exact_mod_cast (show (0:ℚ) ≤ B t from le_max_right _ _))

theorem slack_one : (1:ℝ) ≤ slack := by norm_num [slack]

theorem direct_card {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) (T : Slice) :
    (T.filter (fun x => x ∈ kids (R (t-1)))).card ≤ 2 := by
  refine (card_le_card (show T.filter (fun x => x ∈ kids (R (t-1))) ⊆ kids (R (t-1))
    from fun _ hx => (mem_filter.mp hx).2)).trans ?_
  rw [fullRoots,if_pos (by omega),two_kids,card_pair (distinct _)]

theorem act_nn (t : ℕ) (U : Slice) (x : Site) :
    0 ≤ siteAct 1 ((chainD).d.B t) ((chainD).d.orph t) ((chainD).d.rootKid t) U x :=
  siteAct_nonneg zero_le_one ((chainD).d.hB t) ((chainD).d.horph t) _ _ _

include hp in
theorem solo_site {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) (U : Slice) (x : Site) :
    rawSolo R e (t,x) * feeB t ≤
      ((if x ∈ kids (R (t-1)) then (slack:ℝ) else 1) * (chainD).factor t) *
      siteAct 1 ((chainD).d.B t) ((chainD).d.orph t) ((chainD).d.rootKid t) U x := by
  have ho := (chainD).d.horph t x
  have hb := (chainD).d.hB t
  have hk : (chainD).d.rootKid t = kids (R (t-1)) := rfl
  by_cases hx : x ∈ kids (R (t-1))
  · rw [if_pos hx]
    refine (direct_rate h path hp lo hi x hx).trans (le_mul_of_one_le_right
      (mul_nonneg (zero_le_one.trans slack_one) ((chainD).hfactor _)) ?_)
    rw [siteAct,hk,if_pos hx,mul_one]
    have := mul_nonneg ho hb
    split <;> linarith
  rw [if_neg hx,one_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (act_nn h path t U x) (run_rate h path lo hi).2)
  have he : rawSolo R e (t,x) = (chainD).d.orph t x := by
    simp only [rawSolo,if_neg hx]
    rfl
  rw [he,show feeB t = (chainD).d.B t from rfl,siteAct,mul_one]
  split_ifs <;> linarith

include hp in
theorem solo_edge {N : ℕ} (Y : Family N) (hr : PairedQ R 0 Y) {t : ℕ}
    (lo : 10 ≤ t) (hi : t ≤ 45) (U : Slice) :
    ∏ x ∈ readDay Y t, solo R B (pinsOf 0 Y) e (t,x) ≤ (chainD).edge t U (readDay Y t) := by
  rcases (readDay Y t).eq_empty_or_nonempty with h0|hne
  · rw [h0,prod_empty,ForestMoment.Chain.edge_empty]
  obtain ⟨l,hl⟩ := paired_day h path Y hr lo hi
  have hrun := (nxtRS_eq_some.mp hl).1
  have hn : ¬ IsFull (readDay Y t) := by intro hf; rw [runsOf_of_full hf] at hrun; cases hrun
  have hlen := one_le_runs_length hne hn hrun
  have hw := (run_rate h path lo hi).1
  have hc : (∏ x ∈ readDay Y t, if x ∈ kids (R (t-1)) then (slack : ℝ) else 1) ≤
      ((chainD).d.w t * feeB t)^l.length := by
    rw [← prod_filter,prod_const]
    refine (pow_le_pow_right₀ slack_one (direct_card h path lo hi _)).trans (hw.trans ?_)
    exact le_self_pow₀ ((one_le_pow₀ slack_one).trans hw) (n:=l.length) (by omega)
  apply le_of_mul_le_mul_right _ (pow_pos (feeB_pos t) l.length)
  simp only [solo,prod_mul_distrib,mul_assoc]
  rw [marks_day Y t hl]
  have hv := prod_le_prod (s:=readDay Y t)
    (fun x _ => mul_nonneg (rawSolo_cap h path hp lo hi x).1 (feeB_pos t).le)
    (fun x _ => solo_site h path hp lo hi U x)
  simp only [prod_mul_distrib,prod_const] at hv
  refine hv.trans ?_
  rw [ForestMoment.Chain.edge,Schedule.edge,hl]
  dsimp only
  have hfac := pow_nonneg ((chainD).hfactor t) (readDay Y t).card
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hfac)
    (prod_nonneg fun x _ => act_nn h path t U x)).trans_eq ?_
  rw [mul_pow]
  ring

#print axioms solo_edge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
