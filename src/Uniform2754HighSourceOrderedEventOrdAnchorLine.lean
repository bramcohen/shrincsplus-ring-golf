import Uniform2754HighSourceOrderedEventOrdAnchorCases

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Anchor
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 800000

variable {x t : C} {a : Arcs x} {d : Choice a t} {K : Finset C} {s : Cert} {p : Prices}

structure PricesOK (d : Choice a t) (s : Cert) (p : Prices) : Prop where
  valid : Valid s p
  busy : d.Y ≠ ∅ → (∃ z, z ∉ s.bad) ∧ Bill s p (maxFee s) s.root (length d) 1 0 ≤ 6
  quiet : d.Y = ∅ → Disjoint (child t) s.bad ∧ Bill s p (quietFee s) s.root (length d) 1 0 ≤ 6

theorem line (h : Realized d K) (hp : PricesOK d s p)
    {n r : ℕ} (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    {L : ℚ} (hL : 0 ≤ L) (hcorr : (∏ i, s.boost i) * s.q^2049 ≤ p.M * L)
    (v : C → ℚ) (fit : Fits s K (pair x)) (ha : ∀ i, 0 ≤ v i)
    (hv : ∀ i, v i ≤ A s K (pair x) i) :
    ∃ c, min (6 * cutB U v c) (Dense.formQ v (t+1023) (t+1024) (t+1025) (t+1026) c) ≤
      L * (6 * budget s n r) := by
  classical
  let R := pair x
  have hr : R.card = 2 := card_pair (by
    intro e
    have : (2:C) = 0 := add_eq_left.mp e.symm
    revert this; decide)
  have hP : 0 ≤ P s K R := prod_nonneg fun i _ => (wt_pos s i _ _ _).le
  have hroot := s.rates.2.2.1
  have ht := h.count.trans hkr
  by_cases he : d.Y = ∅
  · obtain ⟨hg,hbill⟩ := hp.quiet he
    have hfree := h.quiet he
    simp only [child,disjoint_insert_left,disjoint_singleton_left] at hg hfree
    have hc := (cut_bound s K R fit ha hv (t+1023+1) (by rw [add_sub_cancel_right]; exact hg.1)).1
    rw [add_sub_cancel_right,decide_eq_false hfree.1] at hc
    have hu := forced_bound s K R fit ha hv
    have h1 := hu [] _ hfree.1 hg.1
    have h2 := hu [t+1023] _ hfree.2.1 hg.2.1
    have h3 := hu [t+1023,t+1024] _ hfree.2.2.1 hg.2.2.1
    have h4 := hu [t+1023,t+1024,t+1025] _ hfree.2.2.2 hg.2.2.2
    rw [show t+1023+1 = t+1024 by ring,decide_eq_false hfree.2.1] at h1
    rw [show t+1024+1 = t+1025 by ring,decide_eq_false hfree.2.2.1] at h2
    rw [show t+1025+1 = t+1026 by ring,decide_eq_false hfree.2.2.2] at h3
    have hm4 : ∀ b, s.force false b ≤ s.force false true := by
      rintro (_|_)
      · exact s.rates.2.2.2.2.2.2.2
      · exact le_rfl
    have h4' := h4.trans (mul_le_mul_of_nonneg_right (hm4 _) hP)
    have hu' : Dense.formQ v (t+1023) (t+1024) (t+1025) (t+1026) (t+1023+1) ≤
        quietFee s * P s K R := by
      unfold Dense.formQ quietFee
      linarith only [hc,h1,h2,h3,h4']
    exact ⟨_,(min_le_right _ _).trans (hu'.trans (pay hp.valid hr hkr hL hcorr
      hp.valid.quiet0 hroot (.inr le_rfl) ht hr1 (Nat.zero_le _) hbill))⟩
  · obtain ⟨⟨z,hz⟩,hbill⟩ := hp.busy he
    have hc := (cut_bound s K R fit ha hv (z+1) (by simpa using hz)).1
    have hm : busyFee s ≤ maxFee s := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hc' : 6 * cutB U v (z+1) ≤ maxFee s * P s K R := by
      have hcost : ∀ b, s.cost b ≤ max (s.cost false) (s.cost true) := by
        rintro (_|_) <;> simp
      unfold maxFee
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right (hcost _) hP)) (by norm_num)
    exact ⟨_,(min_le_left _ _).trans (hc'.trans (pay hp.valid hr hkr hL hcorr
      (hp.valid.busy0.trans hm) hroot (.inr le_rfl) ht hr1 (Nat.zero_le _) hbill))⟩

#print axioms line
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Anchor
