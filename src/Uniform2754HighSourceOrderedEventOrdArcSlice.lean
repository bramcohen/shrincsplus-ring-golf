import Uniform2754HighSourceOrderedEventOrdArcLine

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace Date.Arc

structure Profile (k : ℚ) (kapt B : ℝ) (orph : Site → ℝ) (a0 : C → ℚ)
    (x t : C) (busy : Bool) where
  a : Model
  p : Prices
  c0 : C
  ms : List ℕ
  L : ℚ
  price : Valid (refCert a) p
  credit : if busy then Busy a p ∧ Covers a x else Quiet a p t
  kap : a.s.kap = k
  cap : kapt + (a.s.bg:ℝ) ≤ (a.s.cap : ℝ)
  bg : ∀ z, orph z * B * kapt ≤ ((a.s.near (cc z) + a.s.bg : ℚ):ℝ)
  length : tot ms = 2048
  lower : 0 ≤ L
  split : L ≤ splitE U (fun j => a0 (c0 + (j : C))) ms 0
  corr : (∏ i, a.s.boost i) * a.s.q^2049 ≤ p.M * L
  size : a.s.bad.card ≤ 247
  cover : ∀ i b n m, Possible x True i (b || decide (i ∈ pair x)) →
    Possible x True (i+1) n → Possible x True (i+1+1) m →
    a.s.allow i b (decide (i ∈ pair x)) n m

theorem row {k : ℚ} (hk : 0 ≤ k) {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site}
    (hkt : 0 ≤ kapt) (actQ : Finset Site → C → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    {p t : C} (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t)
    {busy : Bool} (d : Profile k kapt B orph (actQ ∅) (2*p-2) t busy)
    {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hne : S.Nonempty)
    (hm : ¬ Meet S (window (p+1023) 4))
    (hh : busy = true ↔ hit ((kids S).image cc) (pair (2*p-2)) t) :
    K0Cases.Row k actQ (window (p+1023) 4) (t+1023) (t+1024) (t+1025) (t+1026) S l := by
  classical
  let K := (kids S).image cc
  let x := 2*p-2
  have hfull : ¬ IsFull S := fun h => by rw [runsOf_of_full h] at hl; contradiction
  have hkr : K.card ≤ l.sum + l.length := by
    unfold K
    rw [card_image_cc, runsOf_sum hfull hl]
    exact kids_card_le_runs hfull hl
  have hgap := gap hm
  have poss (i : C) : Possible x True i (decide (i ∈ K ∪ pair x)) := by
    refine ⟨fun hi => decide_eq_true (mem_union_right _ hi),?_⟩
    intro m h
    apply decide_eq_false
    rcases h with rfl|rfl|rfl
    · exact hgap.1
    · exact hgap.2.1
    · exact hgap.2.2
  have fit : Fits (cert d.a K (pair x)) K (pair x) := by
    intro i
    refine ⟨?_,rfl,rfl,rfl⟩
    apply d.cover i _ _ _ _ (poss _) (poss _)
    simpa [K,x] using poss i
  have hr : (pair x).card = 2 := card_pair (by
    intro h
    have : (2:C) = 0 := add_eq_left.mp h.symm
    revert this; decide)
  have hx : x ∈ K ∪ pair x := mem_union_right _ (by simp [pair])
  have hy : x+2 ∈ K ∪ pair x := mem_union_right _ (by simp [pair])
  have hb := activity (s := cert d.a K (pair x)) (hA S) hR d.bg hkt d.cap
  have h1 : hit K (pair x) t → Busy d.a d.p ∧ Covers d.a x := by
    intro h
    have hc := d.credit
    rw [if_pos (hh.mpr h)] at hc
    exact hc
  have h2 : ¬ hit K (pair x) t → Quiet d.a d.p t := by
    intro h
    have hc := d.credit
    rw [if_neg (mt hh.mp h)] at hc
    exact hc
  obtain ⟨c,hc⟩ := line d.price hr hkr (one_le_runs_length hne hfull hl) hf h1 h2
    (fun hr hn hh hmask => two hmask hl hr hn (far_kid hh) hne)
    d.lower d.corr d.size _ fit (hact S) hb
  refine ⟨c,d.c0,d.ms,d.length,?_⟩
  have hform : ((Dense.formQ (actQ S) (t+1023) (t+1024) (t+1025) (t+1026) c : ℚ):ℝ) =
      formB U 6 (actQ S) (t+1023) (t+1024) (t+1025) (t+1026) c := by
    unfold Dense.formQ formB
    norm_num
  have hpot : ((1 * budget (refCert d.a) l.sum l.length : ℚ):ℝ) =
      slicePot 6 (k:ℝ) 6 S (window (p+1023) 4) l := by
    unfold slicePot budget xiW xiInd
    rw [listPot_eq_pow]
    simp [hm,refCert,cert,adjusted,d.kap]
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr d.split)
    (slicePot_nonneg (by norm_num : (0:ℝ) ≤ 6) hk' (by norm_num : (1:ℝ) ≤ 6) _ _ _))
  rw [← hform,← hpot]
  exact_mod_cast hc

end Date.Arc
open Date

theorem sliceStep_K0_arc {k : ℚ} (hk : 0 ≤ k) {kapt B : ℝ} {orph : Site → ℝ}
    {rootKid : Finset Site} (hkt : 0 ≤ kapt)
    (actQ : Finset Site → C → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (p t : C) (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t)
    (busy : Arc.Profile k kapt B orph (actQ ∅) (2*p-2) t true)
    (quiet : Arc.Profile k kapt B orph (actQ ∅) (2*p-2) t false)
    (meet : Profile k kapt B orph (actQ ∅) (2*p-2) t False) :
    SliceStep 6 (k:ℝ) kapt 6 (↑U) B (window (p+1023) 4) (window (t+1023) 4)
      orph rootKid curRS nxtRS := by
  classical
  rw [four_window t]
  apply K0Cases.step hk actQ hact hA
  intro S l hl hne
  by_cases m : Meet S (window (p+1023) 4)
  · exact Date.row hk hkt actQ hact hA hR hf meet hl hne (by simp [m])
  · by_cases hh : Arc.hit ((kids S).image cc) (pair (2*p-2)) t
    · exact Arc.row hk hkt actQ hact hA hR hf busy hl hne m (by simp [hh])
    · exact Arc.row hk hkt actQ hact hA hR hf quiet hl hne m (by simp [hh])

#print axioms sliceStep_K0_arc
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
