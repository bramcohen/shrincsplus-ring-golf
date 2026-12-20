import Uniform2754HighSourceOrderedEventOrdAnchorLine

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace Date.Anchor

structure Profile (k : ℚ) (kapt B : ℝ) (orph : Site → ℝ) (a0 : C → ℚ)
    {x t : C} {a : Arcs x} (pick : Choice a t) where
  s : Cert
  p : Prices
  c0 : C
  ms : List ℕ
  L : ℚ
  price : PricesOK pick s p
  kap : s.kap = k
  cap : kapt + (s.bg:ℝ) ≤ (s.cap : ℝ)
  bg : ∀ z, orph z * B * kapt ≤ ((s.near (cc z) + s.bg : ℚ):ℝ)
  length : tot ms = 2048
  lower : 0 ≤ L
  split : L ≤ splitE U (fun j => a0 (c0 + (j : C))) ms 0
  corr : (∏ i, s.boost i) * s.q^2049 ≤ p.M * L
  cover : ∀ i b n m, possible pick i (b || decide (i ∈ pair x)) →
    possible pick (i+1) n → possible pick (i+1+1) m →
    s.allow i b (decide (i ∈ pair x)) n m

theorem row {k : ℚ} (hk : 0 ≤ k) {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site}
    (hkt : 0 ≤ kapt) (actQ : Finset Site → C → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    {p t : C} (hR : rootKid.image cc ⊆ pair (2*p-2))
    (a : Arcs (2*p-2)) (profiles : ∀ pick : Choice a t, Profile k kapt B orph (actQ ∅) pick)
    {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hne : S.Nonempty)
    (hm : Meet S (window (p+1023) 4)) :
    K0Cases.Row k actQ (window (p+1023) 4) (t+1023) (t+1024) (t+1025) (t+1026) S l := by
  classical
  let K := (kids S).image cc
  let x := 2*p-2
  have hfull : ¬ IsFull S := fun h => by rw [runsOf_of_full h] at hl; contradiction
  have hkr : K.card ≤ l.sum + l.length := by
    unfold K
    rw [card_image_cc, runsOf_sum hfull hl]
    exact kids_card_le_runs hfull hl
  obtain ⟨pick,hr⟩ := select a t K
  let d := profiles pick
  have fit : Fits d.s K (pair x) := by
    intro i
    apply d.cover i _ _ _ _ (admissible pick hr _) (admissible pick hr _)
    simpa [K,x] using admissible pick hr i
  have hb := activity (s := d.s) (hA S) hR d.bg hkt d.cap
  obtain ⟨c,hc⟩ := line hr d.price hkr (one_le_runs_length hne hfull hl)
    d.lower d.corr _ fit (hact S) hb
  refine ⟨c,d.c0,d.ms,d.length,?_⟩
  have hform : ((Dense.formQ (actQ S) (t+1023) (t+1024) (t+1025) (t+1026) c : ℚ):ℝ) =
      formB U 6 (actQ S) (t+1023) (t+1024) (t+1025) (t+1026) c := by
    unfold Dense.formQ formB
    norm_num
  have hpot : ((6 * budget d.s l.sum l.length : ℚ):ℝ) =
      slicePot 6 (k:ℝ) 6 S (window (p+1023) 4) l := by
    unfold slicePot budget xiW xiInd
    rw [listPot_eq_pow]
    simp [hm,d.kap]
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr d.split)
    (slicePot_nonneg (by norm_num : (0:ℝ) ≤ 6) hk' (by norm_num : (1:ℝ) ≤ 6) _ _ _))
  rw [← hform,← hpot]
  exact_mod_cast hc

end Date.Anchor
open Date

/-- Separate miss profiles according to the child window. In the meet
case it suffices to price choices of two quiet sites and at most one
occupied child site. None of the price inputs depend on the parent set. -/
theorem sliceStep_K0_anchor {k : ℚ} (hk : 0 ≤ k) {kapt B : ℝ} {orph : Site → ℝ}
    {rootKid : Finset Site} (hkt : 0 ≤ kapt)
    (actQ : Finset Site → C → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (p t : C) (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t)
    (busy : Arc.Profile k kapt B orph (actQ ∅) (2*p-2) t true)
    (quiet : Arc.Profile k kapt B orph (actQ ∅) (2*p-2) t false)
    (a : Anchor.Arcs (2*p-2))
    (meet : ∀ pick : Anchor.Choice a t, Anchor.Profile k kapt B orph (actQ ∅) pick) :
    SliceStep 6 (k:ℝ) kapt 6 (↑U) B (window (p+1023) 4) (window (t+1023) 4)
      orph rootKid curRS nxtRS := by
  classical
  rw [four_window t]
  apply K0Cases.step hk actQ hact hA
  intro S l hl hne
  by_cases m : Meet S (window (p+1023) 4)
  · exact Anchor.row hk hkt actQ hact hA hR a meet hl hne m
  · by_cases hh : Arc.hit ((kids S).image cc) (pair (2*p-2)) t
    · exact Arc.row hk hkt actQ hact hA hR hf busy hl hne m (by simp [hh])
    · exact Arc.row hk hkt actQ hact hA hR hf quiet hl hne m (by simp [hh])

#print axioms sliceStep_K0_anchor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
