import Uniform2754HighSourceOrderedEventOrdArcGeometry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Arc
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

structure Busy (a : Model) (p : Prices) : Prop where
  huge : fee a p (maxFee (refCert a)) a.s.root 1800 1 0 ≤ 1
  large : fee a p (busyFee (refCert a)) a.s.root 900 1 0 ≤ 1
  long : fee a p (busyFee (refCert a)) a.s.root 450 1 1 ≤ 1
  many : fee a p (busyFee (refCert a)) a.s.root 0 2 1 ≤ 1
  short : fee a p (busyFee (refCert a)) a.s.rate 0 1 2 ≤ 1

structure Quiet (a : Model) (p : Prices) (t : C) : Prop where
  huge : fee a p (maxFee (refCert a)) a.s.root 1800 1 0 ≤ 1
  quiet : fee a p (quietFee (refCert a)) a.s.root 0 1 0 ≤ 1
  good : t+1023 ∉ a.s.bad ∧ t+1024 ∉ a.s.bad ∧ t+1025 ∉ a.s.bad ∧ t+1026 ∉ a.s.bad

def hit (K R : Finset C) (t : C) :=
  Dense.Hit (K ∪ R) (t+1023) (t+1024) (t+1025) (t+1026)

theorem line {a : Model} {p : Prices} (h : Valid (refCert a) p)
    {K R : Finset C} (hr : R.card = 2) {n r : ℕ} (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    {x t : C} (hf : Aligned x t)
    (hb : hit K R t → Busy a p ∧ Covers a x)
    (hq : ¬ hit K R t → Quiet a p t)
    (hs : r = 1 → n < 450 → (∃ c ∈ K ∪ R, Far x c) → Covers a x →
      Disjoint K R ∧ 2 ≤ (paid a K R).card)
    {L : ℚ} (hL : 0 ≤ L) (hcorr : (∏ i, a.s.boost i) * a.s.q^2049 ≤ p.M * L)
    (hbad : a.s.bad.card ≤ 247)
    (v : C → ℚ) (fit : Fits (cert a K R) K R) (ha : ∀ i, 0 ≤ v i)
    (hv : ∀ i, v i ≤ A (cert a K R) K R i) :
    ∃ c, min (6 * cutB U v c) (Dense.formQ v (t+1023) (t+1024) (t+1025) (t+1026) c) ≤
      L * (1 * budget (refCert a) n r) := by
  classical
  let s := cert a K R
  have hP : 0 ≤ P s K R := prod_nonneg fun i _ => (wt_pos s i _ _ _).le
  have hroot := a.rates.2.2.1
  by_cases hhuge : 1800 ≤ K.card
  · have hz : ∃ z, z ∉ a.s.bad := by
      by_contra! hall
      rw [eq_univ_of_forall hall] at hbad
      simp at hbad
    obtain ⟨z,hz⟩ := hz
    have hc := (cut_bound s K R fit ha hv (z+1) (by rw [add_sub_cancel_right]; exact hz)).1
    have hm : busyFee (refCert a) ≤ maxFee (refCert a) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hc' : 6 * cutB U v (z+1) ≤ maxFee (refCert a) * P s K R := by
      have hcost : ∀ b, s.cost b ≤ max (a.s.cost false) (a.s.cost true) := by
        rintro (_|_)
        · exact le_max_left _ _
        · exact le_max_right _ _
      unfold maxFee
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right (hcost _) hP)) (by norm_num)
    refine ⟨_, (min_le_left _ _).trans (hc'.trans ?_)⟩
    exact pay_arc a K R h hr hkr hL hcorr (h.busy0.trans hm) hroot (.inr le_rfl)
      (hhuge.trans hkr) hr1 (Nat.zero_le _) (by
        by_cases hh : hit K R t
        · exact (hb hh).1.huge
        · exact (hq hh).huge)
  have hz : ∃ z, z ∉ (K ∪ R) ∪ a.s.bad := by
    by_contra! hall
    have hh : ((K ∪ R) ∪ a.s.bad).card = 2049 := by rw [eq_univ_of_forall hall]; simp
    have := card_union_le K R
    have := card_union_le (K ∪ R) a.s.bad
    omega
  obtain ⟨z,hz⟩ := hz
  rw [mem_union,not_or] at hz
  have hc := (cut_bound s K R fit ha hv (z+1) (by rw [add_sub_cancel_right]; exact hz.2)).1
  simp only [add_sub_cancel_right, decide_eq_false hz.1] at hc
  refine ⟨z+1,?_⟩
  by_cases hh : hit K R t
  · obtain ⟨hp,hm⟩ := hb hh
    have hc' : 6 * cutB U v (z+1) ≤ busyFee (refCert a) * P s K R := by
      unfold busyFee
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    refine (min_le_left _ _).trans (hc'.trans ?_)
    by_cases hl : 900 ≤ K.card
    · exact pay_arc a K R h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl)
        (hl.trans hkr) hr1 (Nat.zero_le _) hp.large
    have hi : ∃ c ∈ K ∪ R, Far x c := by
      rcases hh with h|h|h|h
      · exact ⟨_,h,hf.1⟩
      · exact ⟨_,h,hf.2.1⟩
      · exact ⟨_,h,hf.2.2.1⟩
      · exact ⟨_,h,hf.2.2.2⟩
    have hd := one hm hr (by omega) hi
    by_cases hn : 450 ≤ n
    · exact pay_arc a K R h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (by omega) hr1 hd hp.long
    by_cases hj : 2 ≤ r
    · exact pay_arc a K R h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (Nat.zero_le _) hj hd hp.many
    obtain ⟨hdj,h2⟩ := hs (by omega) (by omega) hi hm
    exact pay_arc a K R h hr hkr hL hcorr h.busy0 le_rfl (.inl hdj) (Nat.zero_le _) hr1 h2 hp.short
  · have hp := hq hh
    have hg := hp.good
    simp only [hit,Dense.Hit,not_or] at hh
    have hu := forced_bound s K R fit ha hv
    have h1 := hu [] _ hh.1 hg.1
    have h2 := hu [t+1023] _ hh.2.1 hg.2.1
    have h3 := hu [t+1023,t+1024] _ hh.2.2.1 hg.2.2.1
    have h4 := hu [t+1023,t+1024,t+1025] _ hh.2.2.2 hg.2.2.2
    rw [show t+1023+1 = t+1024 by ring,decide_eq_false hh.2.1] at h1
    rw [show t+1024+1 = t+1025 by ring,decide_eq_false hh.2.2.1] at h2
    rw [show t+1025+1 = t+1026 by ring,decide_eq_false hh.2.2.2] at h3
    have hm4 : ∀ b, s.force false b ≤ s.force false true := by
      rintro (_|_)
      · exact s.rates.2.2.2.2.2.2.2
      · exact le_rfl
    have h4' := h4.trans (mul_le_mul_of_nonneg_right (hm4 _) hP)
    have hu' : Dense.formQ v (t+1023) (t+1024) (t+1025) (t+1026) (z+1) ≤
        quietFee s * P s K R := by
      unfold Dense.formQ quietFee
      linarith only [hc,h1,h2,h3,h4']
    have hu'' : Dense.formQ v (t+1023) (t+1024) (t+1025) (t+1026) (z+1) ≤
        quietFee (refCert a) * P s K R := by
      simpa only [quietFee,s,refCert,cert,adjusted] using hu'
    refine (min_le_right _ _).trans (hu''.trans ?_)
    exact pay_arc a K R h hr hkr hL hcorr h.quiet0 hroot (.inr le_rfl)
      (Nat.zero_le _) hr1 (Nat.zero_le _) hp.quiet

#print axioms line
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Arc
