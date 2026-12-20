import Uniform2754HighSourceOrderedEventOrdWordSoloRate
import Uniform2754HighSourceOrderedEventOrdPinSoloMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) (w t))
local notation "P" => parameters large wide z
local notation "R" => fullRoots path w
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S
local notation "chainD" => ForestMoment.extend (schedule large wide z w path)
local notation "feeB" => (fun t => 1+(B t:ℝ))

section
variable {N : ℕ} (Y : Family N)
theorem paired_day (hr : PairedQ R 0 Y) {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) :
    ∃ l, nxtRS (readDay Y t) = some l := by
  have hq (x : Site) (hx : x ∈ readDay Y t) :
      x ∉ R t ∧ (sh x ∈ readDay Y t ∨ ∃ y ∈ readDay Y t, sh y = x) := by
    unfold readDay at *
    split at hx
    · rename_i ht
      rw [dif_pos ht]
      simpa only [Nat.zero_add] using hr ⟨t,ht⟩ x hx
    contradiction
  have hn : ¬ IsFull (readDay Y t) := by
    intro hf
    have hm : rt path w (t-1) ∈ readDay Y t := hf _
    exact (hq _ hm).1 (by simp [fullRoots,show 1 ≤ t by omega,hi])
  refine ⟨_,(nxtRS_eq_some_iff_sites hn).mpr ⟨rfl,?_⟩⟩
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  rcases (hq x hx).2 with hs|⟨y,hy,rfl⟩
  · exact Or.inr (mem_image.mpr ⟨sh x,hs,cc_sh x⟩)
  · exact Or.inl (mem_image.mpr ⟨y,hy,by rw [cc_sh,add_sub_cancel_right]⟩)

theorem marks_day (t : ℕ) {l : List ℕ} (hl : nxtRS (readDay Y t) = some l) :
    (∏ x ∈ readDay Y t, PinFlow.marked B (pinsOf 0 Y) t x) * (1+(B t : ℝ))^l.length =
      (1+(B t : ℝ))^(readDay Y t).card := by
  simp only [PinFlow.marked,pin_day,Rat.cast_pow,Rat.cast_add,Rat.cast_one,apply_ite
    (fun n : ℕ => (1+(B t:ℝ))^n),pow_zero,pow_one]
  rw [← prod_filter,prod_const,← pow_add,count_marks _ hl]

end

theorem margin_one (t : ℕ) : (1:ℝ) ≤ margin large t := by
  cases large <;> unfold margin <;> split_ifs <;> norm_num

theorem feeB_pos (t : ℕ) : 0 < feeB t :=
  add_pos_of_pos_of_nonneg zero_lt_one (by exact_mod_cast (show (0:ℚ) ≤ B t from le_max_right _ _))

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
      ((if x ∈ kids (R (t-1)) then (margin large t:ℝ) else 1) * (chainD).factor t) *
      siteAct 1 ((chainD).d.B t) ((chainD).d.orph t) ((chainD).d.rootKid t) U x := by
  have ho := (chainD).d.horph t x
  have hb := (chainD).d.hB t
  have hk : (chainD).d.rootKid t = kids (R (t-1)) := rfl
  by_cases hx : x ∈ kids (R (t-1))
  · rw [if_pos hx]
    refine (direct_rate large wide z w path hp lo hi x hx).trans (le_mul_of_one_le_right
      (mul_nonneg (zero_le_one.trans (margin_one large t)) ((chainD).hfactor _)) ?_)
    rw [siteAct,hk,if_pos hx,mul_one]
    have := mul_nonneg ho hb
    split <;> linarith
  rw [if_neg hx,one_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (act_nn large wide z w path t U x) (run_rate large wide z w path lo hi).2)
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
  obtain ⟨l,hl⟩ := paired_day w path Y hr lo hi
  have hrun := (nxtRS_eq_some.mp hl).1
  have hn : ¬ IsFull (readDay Y t) := by intro hf; rw [runsOf_of_full hf] at hrun; cases hrun
  have hlen := one_le_runs_length hne hn hrun
  have hw := (run_rate large wide z w path lo hi).1
  have hc : (∏ x ∈ readDay Y t, if x ∈ kids (R (t-1)) then (margin large t : ℝ) else 1) ≤
      ((chainD).d.w t * feeB t)^l.length := by
    rw [← prod_filter,prod_const]
    refine (pow_le_pow_right₀ (margin_one large t) (direct_card w path lo hi _)).trans (hw.trans ?_)
    exact le_self_pow₀ ((one_le_pow₀ (margin_one large t)).trans hw) (n:=l.length) (by omega)
  apply le_of_mul_le_mul_right _ (pow_pos (feeB_pos large wide z t) l.length)
  simp only [solo,prod_mul_distrib,mul_assoc]
  rw [marks_day large wide z Y t hl]
  have hv := prod_le_prod (s:=readDay Y t)
    (fun x _ => mul_nonneg (raw_nn large wide z w path t x) (feeB_pos large wide z t).le)
    (fun x _ => solo_site large wide z w path hp lo hi U x)
  simp only [prod_mul_distrib,prod_const] at hv
  refine hv.trans ?_
  rw [ForestMoment.Chain.edge,Schedule.edge,hl]
  dsimp only
  have hfac := pow_nonneg ((chainD).hfactor t) (readDay Y t).card
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hfac)
    (prod_nonneg fun x _ => act_nn large wide z w path t U x)).trans_eq ?_
  rw [mul_pow]
  ring

include hp in
theorem empty_bundle_le {N : ℕ} {Y : Family N} (hy : Y ∈ middle R N 36) :
    (∏ p ∈ pinsOf 0 Y, PinFlow.marked B (pinsOf 0 Y) p.1 p.2) *
      (∏ p ∈ pinsOf 0 Y, rawSolo R e p) ≤ (chainD).mass (readDay Y) 36 9 ∅ := by
  obtain ⟨hl,ht⟩ := mem_filter.mp hy
  obtain ⟨hm,hq⟩ := mem_filter.mp hl
  have hr := (mem_filter.mp hm).2.2
  have h9 : readDay Y 9 = ∅ := by
    unfold readDay
    split
    · exact hq _ (by simp)
    · rfl
  rw [mul_comm,← prod_mul_distrib,← h9,chain_mass_prod]
  change (∏ p ∈ pinsOf 0 Y, solo R B (pinsOf 0 Y) e p) ≤ _
  rw [prod_pins hq ht]
  apply prod_le_prod
  · intro j _
    exact prod_nonneg fun x _ => mul_nonneg (raw_nn large wide z w path (10+j) x) (marked_nonneg (fun t => le_max_right _ _))
  · intro j hj
    have hj' := mem_range.mp hj
    exact solo_edge large wide z w path hp Y hr (t:=10+j) (by omega) (by omega) _

#print axioms empty_bundle_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
