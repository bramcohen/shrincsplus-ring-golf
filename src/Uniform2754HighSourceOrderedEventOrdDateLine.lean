import Uniform2754HighSourceOrderedEventOrdDateBudget
import Uniform2754HighSourceOrderedEventOrdDateGeometry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1200000

theorem line_price {s : Cert} {p : Prices} (h : Valid s p)
    {K R : Finset C} (hr : R.card = 2) {n r : ℕ} (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    {x : C} (hx : x ∈ K ∪ R) (hy : x+2 ∈ K ∪ R)
    (miss : Prop) [Decidable miss] (hm : miss → x+1 ∉ K ∪ R ∧ x-1 ∉ K ∪ R)
    (hp : if miss then Uncredited s p else Credited s p)
    (short : r = 1 → n < 500 → (∃ c ∈ K ∪ R, Far x c) →
      Disjoint K R ∧ 4 ≤ (Dense.starts (K ∪ R)).card)
    {L : ℚ} (hL : 0 ≤ L) (hcorr : (∏ i, s.boost i) * s.q^2049 ≤ p.M * L)
    (c1 c2 c3 c4 : C) (hf : Far x c1 ∧ Far x c2 ∧ Far x c3 ∧ Far x c4)
    (hs : c1+1 = c2 ∧ c2+1 = c3 ∧ c3+1 = c4)
    (hg : c1 ∉ s.bad ∧ c2 ∉ s.bad ∧ c3 ∉ s.bad ∧ c4 ∉ s.bad) (hbad : s.bad.card ≤ 147)
    (a : C → ℚ) (fit : Fits s K R) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i) :
    ∃ c, min (6 * cutB U a c) (Dense.formQ a c1 c2 c3 c4 c) ≤
      L * ((if miss then 1 else 6) * budget s n r) := by
  classical
  have hP : 0 ≤ P s K R := prod_nonneg fun i _ => (wt_pos s i _ _ _).le
  have hroot := s.rates.2.2.1
  have htwo : miss → 2 ≤ (Dense.starts (K ∪ R)).card := fun m =>
    Dense.isolated_starts hx (hr.ge.trans (card_le_card subset_union_right)) (hm m).2 (hm m).1
  by_cases hhuge : 1900 ≤ K.card
  · have hc := (cut_bound s K R fit ha hb (c1+1) (by simpa using hg.1)).1
    have hmax : busyFee s ≤ maxFee s := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hf0 := h.busy0.trans hmax
    have hc' : 6 * cutB U a (c1+1) ≤ maxFee s * P s K R := by
      have hcost : ∀ b, s.cost b ≤ max (s.cost false) (s.cost true) := by
        rintro (_|_) <;> simp
      unfold maxFee
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right (hcost _) hP)) (by norm_num)
    refine ⟨_, (min_le_left _ _).trans (hc'.trans ?_)⟩
    by_cases m : miss
    · rw [if_pos m] at hp ⊢
      exact pay h hr hkr hL hcorr hf0 hroot (.inr le_rfl) (hhuge.trans hkr) hr1 (htwo m) hp.huge
    · rw [if_neg m] at hp ⊢
      exact pay h hr hkr hL hcorr hf0 hroot (.inr le_rfl) (hhuge.trans hkr) hr1 (Nat.zero_le _) hp.huge
  have hz : ∃ z, z ∉ (K ∪ R) ∪ s.bad := by
    by_contra! hall
    have hh : ((K ∪ R) ∪ s.bad).card = 2049 := by rw [eq_univ_of_forall hall]; simp
    have := card_union_le K R
    have := card_union_le (K ∪ R) s.bad
    omega
  obtain ⟨z,hz⟩ := hz
  rw [mem_union,not_or] at hz
  have hc := (cut_bound s K R fit ha hb (z+1) (by simpa using hz.2)).1
  simp only [add_sub_cancel_right, decide_eq_false hz.1] at hc
  have hc' : 6 * cutB U a (z+1) ≤ busyFee s * P s K R := by
    unfold busyFee
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  refine ⟨z+1,?_⟩
  by_cases hl : 1000 ≤ K.card
  · refine (min_le_left _ _).trans (hc'.trans ?_)
    by_cases m : miss
    · rw [if_pos m] at hp ⊢
      exact pay h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (hl.trans hkr) hr1 (htwo m) hp.large
    · rw [if_neg m] at hp ⊢
      exact pay h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (hl.trans hkr) hr1
        (Dense.one_start ⟨_,hx⟩ ⟨_,hz.1⟩) hp.large
  have hi : Dense.Hit (K ∪ R) c1 c2 c3 c4 → ∃ c ∈ K ∪ R, Far x c := by
    rintro (h|h|h|h)
    · exact ⟨_,h,hf.1⟩
    · exact ⟨_,h,hf.2.1⟩
    · exact ⟨_,h,hf.2.2.1⟩
    · exact ⟨_,h,hf.2.2.2⟩
  have hd := count_starts hx hy ⟨_,hz.1⟩ _ miss hi hm
    (fun _ => by have := card_union_le K R; omega)
  by_cases hit : Dense.Hit (K ∪ R) c1 c2 c3 c4
  · refine (min_le_left _ _).trans (hc'.trans ?_)
    rw [if_pos hit] at hd
    by_cases m : miss
    · rw [if_pos m] at hp hd ⊢
      by_cases hn : 500 ≤ n
      · exact pay h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (by omega) hr1 hd hp.long
      by_cases hj : 2 ≤ r
      · exact pay h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (Nat.zero_le _) hj hd hp.many
      obtain ⟨hdj,h4⟩ := short (by omega) (by omega) (hi hit)
      exact pay h hr hkr hL hcorr h.busy0 le_rfl (.inl hdj) (Nat.zero_le _) hr1 h4 hp.short
    · rw [if_neg m] at hp hd ⊢
      exact pay h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (Nat.zero_le _) hr1 hd hp.hit
  · rw [if_neg hit] at hd
    simp only [Dense.Hit,not_or] at hit
    have hu := forced_bound s K R fit ha hb
    have h1 := hu [] c1 hit.1 hg.1
    have h2 := hu [c1] c2 hit.2.1 hg.2.1
    have h3 := hu [c1,c2] c3 hit.2.2.1 hg.2.2.1
    have h4 := hu [c1,c2,c3] c4 hit.2.2.2 hg.2.2.2
    rw [hs.1,decide_eq_false hit.2.1] at h1
    rw [hs.2.1,decide_eq_false hit.2.2.1] at h2
    rw [hs.2.2,decide_eq_false hit.2.2.2] at h3
    have hm4 : ∀ b, s.force false b ≤ s.force false true := by
      rintro (_|_)
      · exact s.rates.2.2.2.2.2.2.2
      · exact le_rfl
    have h4' := h4.trans (mul_le_mul_of_nonneg_right (hm4 _) hP)
    have hu' : Dense.formQ a c1 c2 c3 c4 (z+1) ≤ quietFee s * P s K R := by
      unfold Dense.formQ quietFee
      linarith only [hc,h1,h2,h3,h4']
    refine (min_le_right _ _).trans (hu'.trans ?_)
    by_cases m : miss
    · rw [if_pos m] at hp hd ⊢
      exact pay h hr hkr hL hcorr h.quiet0 hroot (.inr le_rfl) (Nat.zero_le _) hr1 hd hp.quiet
    · rw [if_neg m] at hp hd ⊢
      exact pay h hr hkr hL hcorr h.quiet0 hroot (.inr le_rfl) (Nat.zero_le _) hr1 hd hp.quiet

#print axioms line_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date
