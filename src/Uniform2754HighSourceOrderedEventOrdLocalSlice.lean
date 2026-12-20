import Uniform2754HighSourceOrderedEventOrdLocalReal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset Date Date.Local
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1200000

theorem sliceStep_K0_local {k v : ℚ} {env : C → ℚ} (hk : 0 ≤ k)
    {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site}
    (h : Background v env kapt B orph)
    (p t : C) (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t)
    (plan : Date.Local.Plan k v env (2*p-2) t) :
    SliceStep 6 (k:ℝ) kapt 6 (↑U) B (window (p+1023) 4) (window (t+1023) 4)
      orph rootKid curRS nxtRS := by
  classical
  intro S l hl
  by_cases hne : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hne] at hl ⊢
    rw [curRS_empty] at hl
    obtain rfl := Option.some.inj hl
    exact sliceStep_empty _ _ _ _ _ _ _ _ _ _ curRS _ curRS_empty
  change runsOf S = some l at hl
  let K := (kids S).image cc
  let x := 2*p-2
  let R := pair x
  have hfull : ¬ IsFull S := fun h => by rw [runsOf_of_full h] at hl; contradiction
  have hkr : K.card ≤ l.sum + l.length := by
    unfold K
    rw [card_image_cc, runsOf_sum hfull hl]
    exact kids_card_le_runs hfull hl
  have hr1 := one_le_runs_length hne hfull hl
  have hg : 1 ≤ gasGam (↑U) 6 kapt B orph rootKid (window (t+1023) 4) nxtRS :=
    gasZ_ge_one (by norm_num) (by norm_num) (h.act rootKid ∅) _ _ nxtRS_empty
  have hp := slicePot_nonneg (by norm_num : (0:ℝ) ≤ 6)
    (by exact_mod_cast hk : (0:ℝ) ≤ k) (by norm_num : (1:ℝ) ≤ 6) S (window (p+1023) 4) l
  refine le_trans ?_ (le_mul_of_one_le_left hp hg)
  have pos (s : Cert) (b : Bounds s.toTable k v env) : ∀ i, 0 ≤ Date.A s K R i := by
    intro i
    obtain ⟨z,rfl⟩ := cc_surj i
    exact_mod_cast (h.act rootKid S z).trans (Date.Local.upper (s := s) h b hR z)
  by_cases hm : Meet S (window (p+1023) 4)
  · obtain ⟨pick,hr⟩ := Anchor.select plan.arcs t K
    let d := plan.met pick
    have fit : Fits d.s K R := by
      intro i
      apply d.cover i _ _ _ _ (Anchor.admissible pick hr _) (Anchor.admissible pick hr _)
      simpa [K,x,R] using Anchor.admissible pick hr i
    obtain ⟨c,hc⟩ := Anchor.line hr d.price hkr hr1 (zero_le_one : (0:ℚ) ≤ 1)
      (by simpa using d.corr) _ fit (pos d.s d.bounds) (fun _ => le_rfl)
    refine (Date.Local.gas (s := d.s) h d.bounds hR c t).trans ?_
    refine (Rat.cast_le.mpr hc).trans ?_
    unfold slicePot budget xiW xiInd
    rw [listPot_eq_pow,d.bounds.kap]
    simp [hm]
  · let d := plan.miss (decide (Arc.hit K R t))
    let s := Arc.cert d.a K R
    have b : Bounds s.toTable k v env := ⟨d.bounds.kap,d.bounds.cap,d.bounds.bg⟩
    have hgap := Date.gap hm
    have poss (i : C) : Possible x True i (decide (i ∈ K ∪ R)) := by
      refine ⟨fun hi => decide_eq_true (mem_union_right _ hi),?_⟩
      intro _ h
      apply decide_eq_false
      rcases h with rfl|rfl|rfl
      · exact hgap.1
      · exact hgap.2.1
      · exact hgap.2.2
    have allowed (i : C) : Date.Local.Allowed x t (decide (Arc.hit K R t)) i
        (decide (i ∈ K ∪ R)) := by
      refine ⟨poss i,?_⟩
      intro hb hi
      have hh := decide_eq_false_iff_not.mp hb
      apply decide_eq_false
      intro hz
      apply hh
      simp only [Anchor.child,mem_insert,mem_singleton] at hi
      unfold Arc.hit Dense.Hit
      rcases hi with rfl|rfl|rfl|rfl
      · exact .inl hz
      · exact .inr (.inl hz)
      · exact .inr (.inr (.inl hz))
      · exact .inr (.inr (.inr hz))
    have fit : Fits s K R := by
      intro i
      refine ⟨?_,rfl,rfl,rfl⟩
      apply d.cover i _ _ _ _ (allowed _) (allowed _)
      simpa [K,x,R] using allowed i
    have hr : R.card = 2 := card_pair (by
      intro h
      have : (2:C) = 0 := add_eq_left.mp h.symm
      revert this; decide)
    have h1 : Arc.hit K R t → Arc.Busy d.a d.p ∧ Arc.Covers d.a x := by
      intro hy
      have hc := d.credit
      rw [if_pos (decide_eq_true hy)] at hc
      exact hc
    have h2 : ¬ Arc.hit K R t → Arc.Quiet d.a d.p t := by
      intro hy
      have hc := d.credit
      rw [if_neg (mt of_decide_eq_true hy)] at hc
      exact hc
    obtain ⟨c,hc⟩ := Arc.line d.price hr hkr hr1 hf h1 h2
      (fun hr hn hh hmask => Arc.two hmask hl hr hn (far_kid hh) hne)
      (zero_le_one : (0:ℚ) ≤ 1) (by simpa using d.corr) d.size _ fit (pos s b) (fun _ => le_rfl)
    refine (Date.Local.gas (s := s) h b hR c t).trans ?_
    refine (Rat.cast_le.mpr hc).trans ?_
    unfold slicePot budget xiW xiInd
    rw [listPot_eq_pow]
    simp [hm,Arc.refCert,Arc.cert,Arc.adjusted,d.bounds.kap]

#print axioms sliceStep_K0_local
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
