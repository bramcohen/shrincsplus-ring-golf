import Uniform2754HighSourceOrderedEventOrdDensePaths
import Uniform2754HighSourceOrderedEventOrdDenseBlocks

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace Dense
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1000000

theorem activity (s : Bool) {kapt B : ℝ} {orph : Site → ℝ} {rootKid S : Finset Site}
    {a : C → ℚ} (hA : siteAct kapt B orph rootKid S = fun x => ((a (cc x) : ℚ) : ℝ))
    (b : ℚ) (h0 : 0 ≤ b) (hb : b ≤ bg) (hbg : ∀ x, orph x * B * kapt ≤ (b:ℝ))
    (hkt : kapt + (b:ℝ) ≤ (cap s : ℝ)) :
    ∀ i, a i ≤ A s ((kids S).image cc) (rootKid.image cc) i := by
  have hb0 : (0:ℝ) ≤ b := by exact_mod_cast h0
  have h2 : 2*kapt + (b:ℝ) ≤ ((2 * cap s : ℚ):ℝ) := by push_cast; linarith
  obtain ⟨hk,hd,hq⟩ := act_bounds_of_siteAct2 hA _ _ _ hbg hkt h2
  intro i
  obtain ⟨z,rfl⟩ := cc_surj i
  have hmem (T : Finset Site) : cc z ∈ T.image cc ↔ z ∈ T :=
    by
      constructor
      · intro h
        obtain ⟨y,hy,e⟩ := mem_image.mp h
        rwa [← cc_inj e]
      · exact fun h => mem_image_of_mem cc h
  by_cases k : z ∈ kids S <;> by_cases r : z ∈ rootKid <;>
    simp only [A,upper,hmem,k,r,decide_true,decide_false,Bool.true_and,Bool.false_and,
      Bool.true_or,Bool.false_or,Bool.false_eq_true,if_true,if_false]
  · exact hd z (mem_inter.mpr ⟨r,k⟩)
  · exact hk z (mem_union_left _ k) (fun h => r (mem_inter.mp h).1)
  · exact hk z (mem_union_right _ r) (fun h => k (mem_inter.mp h).2)
  · refine (hq _ ?_).trans hb
    intro y hy he
    obtain rfl := cc_inj he
    exact (mem_union.mp hy).elim k r

theorem cert (s : Bool) {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → C → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (As : Finset C) (c1 c2 c3 c4 : C) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (hne : S.Nonempty) (hfull : ¬ IsFull S) (hH : 2049 ≤ 7 * (kids S ∪ rootKid).card ∨ Meet S As)
    (hshape : Shape S rootKid As c1 c2 c3 c4)
    (hb : ∀ i, actQ S i ≤ A s ((kids S).image cc) (rootKid.image cc) i) :
    ∃ (c c0 : C) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB U (actQ S) c : ℚ) : ℝ)) (formB U 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE U (fun k => actQ ∅ (c0 + (k : C))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kap s : ℚ) : ℝ) 6 S As l := by
  classical
  have hcard : ((kids S).image cc).card = (kids S).card :=
    card_image_of_injective _ (fun _ _ => cc_inj)
  have hden : 291 ≤ ((kids S).image cc).card ∨ ¬ ¬ Meet S As := by
    rcases hH with hH | hH
    · left
      have := card_union_le (kids S) rootKid
      omega
    exact Or.inr (not_not.mpr hH)
  have hnon : ((kids S).image cc).Nonempty := by
    obtain ⟨y,hy⟩ := hne
    exact ⟨_,mem_image_of_mem cc ((mem_kids S (step y false)).mpr ⟨y,hy,false,rfl⟩)⟩
  have hk : ((kids S).image cc).card ≤ l.sum + l.length := by
    rw [hcard, runsOf_sum hfull hl]
    exact kids_card_le_runs hfull hl
  have he : ∃ c, min (6 * cutB U (actQ S) c) (formQ (actQ S) c1 c2 c3 c4 c) ≤
      (if ¬ Meet S As then 1 else 6) * budget s l.sum l.length := by
    rcases hshape with ⟨x,hx,hy,hm,hf⟩ | ⟨hr,hm⟩
    · simp only [image_union] at hm
      exact line_price s ((kids S).image cc) (rootKid.image cc) l.sum l.length
        (card_image_le.trans hrk) hk (one_le_runs_length hne hfull hl)
        (mem_union_right _ hx) (mem_union_right _ hy) (¬ Meet S As) hden hm
        c1 c2 c3 c4 hf _ (hact S) hb
    · simp only [image_union] at hm
      exact few_price s _ _ _ _ hr hk (one_le_runs_length hne hfull hl) hnon
        (¬ Meet S As) hden hm c1 c2 c3 c4 _ (hact S) hb
  obtain ⟨c,hc⟩ := he
  refine ⟨c,0,[2047],tot_single,?_⟩
  have hsplit : (1 : ℝ) ≤ ((splitE U (fun k => actQ ∅ (0 + (k : C))) [2047] 0 : ℚ) : ℝ) := by
    exact_mod_cast one_le_splitE_single (by norm_num) (fun i => hact ∅ _)
  have hpos : (0:ℝ) ≤ (kap s:ℝ) := by exact_mod_cast (rates s).2.2.1.le
  refine le_trans ?_ (le_mul_of_one_le_left
    (slicePot_nonneg (by norm_num : (0:ℝ) ≤ 6) hpos (by norm_num : (1:ℝ) ≤ 6) S As l) hsplit)
  have hform : ((formQ (actQ S) c1 c2 c3 c4 c : ℚ):ℝ) = formB U 6 (actQ S) c1 c2 c3 c4 c := by
    unfold formQ formB
    norm_num
  have hpot : (((if ¬ Meet S As then 1 else 6) * budget s l.sum l.length : ℚ):ℝ) =
      slicePot 6 ((kap s:ℚ):ℝ) 6 S As l := by
    unfold slicePot budget xiW xiInd
    rw [listPot_eq_pow]
    cases s <;> by_cases m : Meet S As <;> simp [m, kap]
  rw [← hform, ← hpot]
  exact_mod_cast hc

end
end Dense

theorem hcert_dense_s10 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (hne : S.Nonempty) (hfull : ¬ IsFull S) (hH : 2049 ≤ 7 * (kids S ∪ rootKid).card ∨ Meet S As)
    (hshape : Dense.Shape S rootKid As c1 c2 c3 c4) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := by
  apply Dense.cert false hrk actQ hact As c1 c2 c3 c4 S l hl hne hfull hH hshape
  exact Dense.activity false (hA S) (4031 / 250000000) (by decide +kernel) (by decide +kernel)
    hbg0 (hkt.trans (by exact_mod_cast (show (132021973 / 25000000 : ℚ) ≤ Dense.cap false by decide +kernel)))

theorem hcert_dense_s16 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (hne : S.Nonempty) (hfull : ¬ IsFull S) (hH : 2049 ≤ 7 * (kids S ∪ rootKid).card ∨ Meet S As)
    (hshape : Dense.Shape S rootKid As c1 c2 c3 c4) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := by
  apply Dense.cert true hrk actQ hact As c1 c2 c3 c4 S l hl hne hfull hH hshape
  exact Dense.activity true (hA S) (1 / 5000000) (by decide +kernel) (by decide +kernel)
    hbg0 (hkt.trans (by exact_mod_cast (show (22925147 / 5000000 : ℚ) ≤ Dense.cap true by decide +kernel)))

#print axioms hcert_dense_s10
#print axioms hcert_dense_s16
#print axioms Dense.shape_worst
#print axioms Dense.shape_hill

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
