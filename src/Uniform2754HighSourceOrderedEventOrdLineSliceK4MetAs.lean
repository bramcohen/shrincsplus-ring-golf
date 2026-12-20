import Uniform2754HighSourceOrderedEventOrdHeavyWindow

/-!
The parent window As determines the credit. The four child coordinates occur
only in formB, so the option A proofs work for any choice of these coordinates.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl

/-- A rational cut estimate with price p suffices when the parent credit covers 6p. -/
theorem hcert_of_cut_price {k p : ℚ} (hk : 0 ≤ k)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ)
    (c : ZMod 2049) (hcut : cutB (8628 / 100000) (actQ S) c ≤ p * 6 ^ l.length * k ^ l.sum)
    (hp : 6 * (p : ℝ) ≤ xiW 6 S As) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun j => actQ ∅ (c0 + (j : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 (k : ℝ) 6 S As l := by
  refine ⟨c, 0, [2047], tot_single, le_trans (min_le_left _ _) ?_⟩
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hsplit : (1 : ℝ) ≤ ((splitE (8628 / 100000) (fun j => actQ ∅ (0 + (j : ZMod 2049))) [2047] 0 : ℚ) : ℝ) := by
    exact_mod_cast one_le_splitE_single (by norm_num) (fun i => hact ∅ _)
  have hs := mul_le_mul_of_nonneg_right hsplit
    (slicePot_nonneg (by norm_num : (0 : ℝ) ≤ 6) hk' (by norm_num : (1 : ℝ) ≤ 6) S As l)
  rw [one_mul] at hs
  refine le_trans ?_ hs
  unfold slicePot
  rw [listPot_eq_pow]
  have hc : ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) ≤ (p : ℝ) * 6 ^ l.length * (k : ℝ) ^ l.sum := by
    exact_mod_cast hcut
  refine le_trans (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 6)) ?_
  rw [mul_assoc (p : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (by positivity)


theorem hcert_stage2_heavy_s10As {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : HeavyWindow.Core rootKid S) (hw : HeavyWindow.Witness rootKid S) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := by
  have hkt2 : 2 * kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((2640435429 / 250000000 : ℚ) : ℝ) := by
    have h1 : ((2640435429 / 250000000 : ℚ) : ℝ) = 2 * ((132021973 / 25000000 : ℚ) : ℝ) - ((4031 / 250000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, hcut⟩ := HeavyWindow.slice_cut kapD10 (132021973 / 25000000) (2640435429 / 250000000) (4031 / 250000000)
    S rootKid hrk h2 hw l hl hhv hdb hbg (HeavyWindow.cut10 (hact S))
  rw [kapD10_eq] at hcut
  refine hcert_of_cut_price (by unfold kapK10; norm_num) actQ hact As c1 c2 c3 c4 S l c hcut ?_
  exact le_trans (by norm_num) (one_le_xiW (by norm_num) S As)

theorem hcert_stage2_heavy_s16As {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : HeavyWindow.Core rootKid S) (hw : HeavyWindow.Witness rootKid S) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := by
  have hkt2 : 2 * kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((45850293 / 5000000 : ℚ) : ℝ) := by
    have h1 : ((45850293 / 5000000 : ℚ) : ℝ) = 2 * ((22925147 / 5000000 : ℚ) : ℝ) - ((1 / 5000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, hcut⟩ := HeavyWindow.slice_cut kapD16 (22925147 / 5000000) (45850293 / 5000000) (1 / 5000000)
    S rootKid hrk h2 hw l hl hhv hdb hbg (HeavyWindow.cut16 (hact S))
  rw [kapD16_eq] at hcut
  refine hcert_of_cut_price (by unfold kapK16; norm_num) actQ hact As c1 c2 c3 c4 S l c hcut ?_
  exact le_trans (by norm_num) (one_le_xiW (by norm_num) S As)

theorem hcert_stage2_met_s10As {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : Stage2core rootKid S) (hmeet : Meet S As) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := by
  have hkt2 : 2 * kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((2640435429 / 250000000 : ℚ) : ℝ) := by
    have h1 : ((2640435429 / 250000000 : ℚ) : ℝ) = 2 * ((132021973 / 25000000 : ℚ) : ℝ) - ((4031 / 250000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, hcut⟩ := stage2_slice_cut_K4s10 S rootKid hrk h2 l hl (hact S) hhv hdb hbg
  rw [kapD10_eq] at hcut
  refine hcert_of_cut_price (by unfold kapK10; norm_num) actQ hact As c1 c2 c3 c4 S l c hcut ?_
  rw [xiW,xiInd,if_pos hmeet,pow_one]
  norm_num

theorem hcert_stage2_met_s16As {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : Stage2core rootKid S) (hmeet : Meet S As) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := by
  have hkt2 : 2 * kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((45850293 / 5000000 : ℚ) : ℝ) := by
    have h1 : ((45850293 / 5000000 : ℚ) : ℝ) = 2 * ((22925147 / 5000000 : ℚ) : ℝ) - ((1 / 5000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, hcut⟩ := stage2_slice_cut_K4s16 S rootKid hrk h2 l hl (hact S) hhv hdb hbg
  rw [kapD16_eq] at hcut
  refine hcert_of_cut_price (by unfold kapK16; norm_num) actQ hact As c1 c2 c3 c4 S l c hcut ?_
  rw [xiW,xiInd,if_pos hmeet,pow_one]
  norm_num

#print axioms hcert_stage2_heavy_s10As
#print axioms hcert_stage2_heavy_s16As
#print axioms hcert_stage2_met_s10As
#print axioms hcert_stage2_met_s16As

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
