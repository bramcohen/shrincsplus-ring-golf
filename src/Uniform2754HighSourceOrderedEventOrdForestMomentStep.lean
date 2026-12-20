import Uniform2754HighSourceOrderedEventOrdForestMomentLocal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset Local
open Date (pair Possible Aligned far_kid)
open Date.Local (Background)
noncomputable section
local notation "C" => ZMod 2049

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem active_bound {k v u L xi credit : ℚ} {env : C → ℚ}
    {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site}
    (h : Background v env kapt B orph)
    (p t : C) (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t)
    (plan : Local.Plan k v u L xi credit env (2*p-2) t)
    {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hne : S.Nonempty) :
    gasZ u xi (siteAct kapt B orph rootKid S) (window (t+1023) 4) nxtRS ≤
      slicePot L k credit S (window (p+1023) 4) l := by
  classical
  let K := (kids S).image cc
  let x := 2*p-2
  let R := pair x
  have hfull : ¬ IsFull S := fun h => by rw [runsOf_of_full h] at hl; contradiction
  have hkr : K.card ≤ l.sum + l.length := by
    unfold K
    rw [card_image_cc, runsOf_sum hfull hl]
    exact kids_card_le_runs hfull hl
  have hr1 := one_le_runs_length hne hfull hl
  have pos (s : Cert) (b : Bounds s.toTable k v env) : ∀ i, 0 ≤ A s K R i := by
    intro i
    obtain ⟨z,rfl⟩ := cc_surj i
    exact_mod_cast (h.act rootKid S z).trans (Local.upper (s := s) h b hR z)
  by_cases hm : Meet S (window (p+1023) 4)
  · obtain ⟨pick,hr⟩ := Date.Anchor.select plan.arcs t K
    let d := plan.met pick
    have fit : Fits d.s K R := by
      intro i
      apply d.cover i _ _ _ _ (Date.Anchor.admissible pick hr _) (Date.Anchor.admissible pick hr _)
      simpa [K,x,R] using Date.Anchor.admissible pick hr i
    obtain ⟨c,hc⟩ := Anchor.line hr d.price hkr hr1 (zero_le_one : (0:ℚ) ≤ 1)
      (by simpa using d.corr) _ fit (pos d.s d.bounds) (fun _ => le_rfl)
    have em : Match d.s.toTable u L xi credit := plan.met_eq pick
    have hg := Local.gas (s := d.s) (S:=S) h d.bounds hR c t
    dsimp only at hg
    have htop := hg.trans ((Rat.cast_le (K:=ℝ)).mpr hc)
    rw [em.run,em.hit] at htop
    refine htop.trans ?_
    unfold slicePot budget xiW xiInd
    rw [listPot_eq_pow,d.bounds.kap]
    simp [hm,em.price,em.parent]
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
    have allowed (i : C) : Local.Allowed x t (decide (Arc.hit K R t)) i
        (decide (i ∈ K ∪ R)) := by
      refine ⟨poss i,?_⟩
      intro hb hi
      have hh := decide_eq_false_iff_not.mp hb
      apply decide_eq_false
      intro hz
      apply hh
      simp only [Date.Anchor.child,mem_insert,mem_singleton] at hi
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
    have em : Match d.a.s u L xi credit := plan.miss_eq _
    have es : Match s.toTable u L xi credit :=
      ⟨em.run,em.price,em.hit,em.parent⟩
    have hg := Local.gas (s := s) (S:=S) h b hR c t
    dsimp only at hg
    have htop := hg.trans ((Rat.cast_le (K:=ℝ)).mpr hc)
    rw [es.run,es.hit] at htop
    refine htop.trans ?_
    unfold slicePot budget xiW xiInd
    rw [listPot_eq_pow]
    simp [hm,Arc.refCert,Arc.cert,Arc.adjusted,d.bounds.kap,em.price]

#print axioms active_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
