import Uniform2754HighSourceOrderedEventOrdLineSliceK4
import Uniform2754HighSourceOrderedEventOrdXiFour
/-!
Stage 2 on a slice whose window is met: option A with the factor `Xi` (danieljperry-c1).
DRAFT, checked standalone (not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.
Imports OrdLineSliceK4 (`Stage2`, `act_bounds_of_siteAct2`, `Pf_line_s10/16`, `cutB_le_K4Ds10/16`) and OrdXiFour
(`xiW_four`, `meet_four_iff`).

`Stage2core`: the stage-2 conditions without the window facts.  `stage2_cut_K4s10/16`: the cut bound of a stage-2 line,
`cutB <= 91 / 100 * 6 ^ R * kappa ^ N`, with no window facts (the first half of `stage2_K4s10/16`).
`stage2_slice_cut_K4s10/16`: the same on a slice.  `xiW_eq_of_meet`: the window weight is `Xi` when the window is met.
`hcert_stage2_met_s10/16`: the body of `hcert` of `sliceStep_K0` for a stage-2 slice with `As = {c1, c2, c3, c4}` and
`Meet S As`: the option A side of the min, `6 cutB <= 6 * (91 / 100) * 6 ^ runs * kappa ^ card S <= Xi * listPot =
slicePot`.  So the doubled rows split as: window met, option A (this file, no window facts); window not met, form (b)
(`hcert_stage2_s10/16`, with the window facts `c_k`, `c_k - 1` off the heavy set, to be supplied by the geometry).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Doubled rows with the window met: option A with the factor `Xi` -/

/-- The stage-2 conditions without the window facts. -/
def Stage2core (rootKid S : Finset Site) : Prop :=
  S.Nonempty ∧ ¬ IsFull S ∧
    (∀ r ∈ rootKid, r ∉ kids S → ∀ z ∈ kids S ∪ rootKid, cc z ≠ cc r + 1 ∧ cc z ≠ cc r - 1) ∧
    (∀ r ∈ rootKid ∩ kids S, ∀ r' ∈ rootKid ∩ kids S, cc r = cc r' ∨ cc r' = cc r + 2 ∨ cc r = cc r' + 2) ∧
    7 * (kids S ∪ rootKid).card < 2049

theorem Stage2.core {rootKid S : Finset Site} {c1 c2 c3 c4 : ZMod 2049} (h : Stage2 rootKid S c1 c2 c3 c4) :
    Stage2core rootKid S :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The cut bound of a stage-2 line at s10 without any window facts (the first half of `stage2_K4s10`). -/
theorem stage2_cut_K4s10 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset Rt : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (hsub : Rt ⊆ H)
    (hRD : ∀ r ∈ Rt, r ∉ Dset) (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) (hH : 7 * H.card < 2049) (N R : ℕ)
    (hcard : H.card ≤ N + R + Rt.card) (hR : 1 ≤ R) (hrho : Rt.card ≤ 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 132021973 / 25000000) (hdb : ∀ v ∈ Dset, act v ≤ 2640435429 / 250000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 4031 / 250000000) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 91 / 100 * 6 ^ R * kapD10 ^ N := by
  obtain ⟨c, h7, h8, -, -⟩ := exists_cut_K3 H hH
  refine ⟨c, ?_⟩
  have hX0 : (0 : ℚ) ≤ 6 ^ R * kapD10 ^ N := by unfold kapD10; positivity
  have hcut := cutB_le_K4Ds10 hact H Dset hDH hD2 hhv hdb hbg c h7 h8
  have hPf := Pf_line_s10 H Dset Rt hDH hD2 hsub hRD hiso N R hcard hR hrho [] (fun v hv => absurd hv List.not_mem_nil) c h7 h8
  have hc1 : c - 1 = c + ((2048 : ℕ) : ZMod 2049) := by
    have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    have e : c + ((2048 : ℕ) : ZMod 2049) = c - 1 + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
    rw [e, this, add_zero]
  have hbg' : act (c - 1) ≤ 4031 / 250000000 := by rw [hc1]; exact hbg _ h8
  have hfront : 1 + act (c - 1) * certTblK4s10.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s10.f cbK4 ≤
      1 + (4031 / 250000000) * (116 / 10) * (100001 / 100000) := by
    rw [K4s10_f_CB]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hbg' (K4s10_th_le _) (K4s10_th_nonneg _) (by norm_num)
  have hfront0 : 0 ≤ 1 + act (c - 1) * certTblK4s10.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s10.f cbK4 := by
    have := K4s10_th_nonneg (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0)
    have := K4s10_f_one cbK4
    have := hact (c - 1)
    positivity
  have hC : cutB (8628 / 100000) act c ≤ 9 / 10 * (6 ^ R * kapD10 ^ N) * (1 + (4031 / 250000000) * (116 / 10) * (100001 / 100000)) := by
    refine le_trans hcut (mul_le_mul ?_ hfront hfront0 (by positivity))
    rw [← mul_assoc]; exact hPf
  refine le_trans hC ?_
  nlinarith [hX0]

/-- The cut bound on a stage-2 slice at s10 without the window facts. -/
theorem stage2_slice_cut_K4s10 (S : Finset Site) (rootKid : Finset Site) (hrk : rootKid.card ≤ 2)
    (h2 : Stage2core rootKid S) (l : List ℕ) (hl : runsOf S = some l) {act : ZMod 2049 → ℚ}
    (hact : ∀ v, 0 ≤ act v)
    (hhv : ∀ z ∈ kids S ∪ rootKid, z ∉ rootKid ∩ kids S → act (cc z) ≤ 132021973 / 25000000)
    (hdb : ∀ z ∈ rootKid ∩ kids S, act (cc z) ≤ 2640435429 / 250000000)
    (hbg : ∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → act v ≤ 4031 / 250000000) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 91 / 100 * 6 ^ l.length * kapD10 ^ l.sum := by
  classical
  obtain ⟨hne, hfull, hiso, hD2, hH⟩ := h2
  have hinj : Function.Injective cc := fun _ _ h => cc_inj h
  set H := (kids S ∪ rootKid).image cc with hHdef
  set Dset := (rootKid ∩ kids S).image cc with hDdef
  set Rt := (rootKid \ kids S).image cc with hRdef
  have hcardH : H.card = (kids S ∪ rootKid).card := Finset.card_image_of_injective _ hinj
  have hcardRt : Rt.card = (rootKid \ kids S).card := Finset.card_image_of_injective _ hinj
  have hunion : (rootKid \ kids S).card + (kids S).card = (kids S ∪ rootKid).card := by
    rw [Finset.card_sdiff_add_card, Finset.union_comm]
  refine stage2_cut_K4s10 hact H Dset Rt ?_ ?_ ?_ ?_ ?_ (by rw [hcardH]; exact hH) l.sum l.length ?_
    (one_le_runs_length hne hfull hl) ?_ ?_ ?_ ?_
  · intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_inter] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · intro v hv v' hv'
    rw [hDdef, Finset.mem_image] at hv hv'
    obtain ⟨z, hz, rfl⟩ := hv
    obtain ⟨z', hz', rfl⟩ := hv'
    exact hD2 z hz z' hz'
  · intro v hv
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_sdiff] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · intro v hv hmem
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [hDdef, Finset.mem_image] at hmem
    obtain ⟨z', hz', he⟩ := hmem
    have := cc_inj he
    subst this
    rw [Finset.mem_sdiff] at hz
    rw [Finset.mem_inter] at hz'
    exact hz.2 hz'.2
  · intro r' hr'
    rw [hRdef, Finset.mem_image] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    rw [Finset.mem_sdiff] at hr
    constructor
    · intro hmem
      rw [hHdef, Finset.mem_image] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      exact (hiso r hr.1 hr.2 z hz).1 hzr
    · intro hmem
      rw [hHdef, Finset.mem_image] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      exact (hiso r hr.1 hr.2 z hz).2 hzr
  · rw [hcardH, hcardRt, runsOf_sum hfull hl]
    have := kids_card_le_runs hfull hl
    omega
  · rw [hcardRt]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) hrk
  · intro v hv hnd
    rw [hHdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    apply hhv z hz
    intro hmem
    exact hnd (Finset.mem_image.2 ⟨z, hmem, rfl⟩)
  · intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact hdb z hz
  · intro v hv
    apply hbg
    intro z hz hzv
    exact hv (Finset.mem_image.2 ⟨z, hz, hzv⟩)

/-- The cut bound of a stage-2 line at s16 without any window facts (the first half of `stage2_K4s16`). -/
theorem stage2_cut_K4s16 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset Rt : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (hsub : Rt ⊆ H)
    (hRD : ∀ r ∈ Rt, r ∉ Dset) (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) (hH : 7 * H.card < 2049) (N R : ℕ)
    (hcard : H.card ≤ N + R + Rt.card) (hR : 1 ≤ R) (hrho : Rt.card ≤ 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 22925147 / 5000000) (hdb : ∀ v ∈ Dset, act v ≤ 45850293 / 5000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 1 / 5000000) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 91 / 100 * 6 ^ R * kapD16 ^ N := by
  obtain ⟨c, h7, h8, -, -⟩ := exists_cut_K3 H hH
  refine ⟨c, ?_⟩
  have hX0 : (0 : ℚ) ≤ 6 ^ R * kapD16 ^ N := by unfold kapD16; positivity
  have hcut := cutB_le_K4Ds16 hact H Dset hDH hD2 hhv hdb hbg c h7 h8
  have hPf := Pf_line_s16 H Dset Rt hDH hD2 hsub hRD hiso N R hcard hR hrho [] (fun v hv => absurd hv List.not_mem_nil) c h7 h8
  have hc1 : c - 1 = c + ((2048 : ℕ) : ZMod 2049) := by
    have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    have e : c + ((2048 : ℕ) : ZMod 2049) = c - 1 + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
    rw [e, this, add_zero]
  have hbg' : act (c - 1) ≤ 1 / 5000000 := by rw [hc1]; exact hbg _ h8
  have hfront : 1 + act (c - 1) * certTblK4s16.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s16.f cbK4 ≤
      1 + (1 / 5000000) * (116 / 10) * (100001 / 100000) := by
    rw [K4s16_f_CB]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hbg' (K4s16_th_le _) (K4s16_th_nonneg _) (by norm_num)
  have hfront0 : 0 ≤ 1 + act (c - 1) * certTblK4s16.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s16.f cbK4 := by
    have := K4s16_th_nonneg (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0)
    have := K4s16_f_one cbK4
    have := hact (c - 1)
    positivity
  have hC : cutB (8628 / 100000) act c ≤ 9 / 10 * (6 ^ R * kapD16 ^ N) * (1 + (1 / 5000000) * (116 / 10) * (100001 / 100000)) := by
    refine le_trans hcut (mul_le_mul ?_ hfront hfront0 (by positivity))
    rw [← mul_assoc]; exact hPf
  refine le_trans hC ?_
  nlinarith [hX0]

/-- The cut bound on a stage-2 slice at s16 without the window facts. -/
theorem stage2_slice_cut_K4s16 (S : Finset Site) (rootKid : Finset Site) (hrk : rootKid.card ≤ 2)
    (h2 : Stage2core rootKid S) (l : List ℕ) (hl : runsOf S = some l) {act : ZMod 2049 → ℚ}
    (hact : ∀ v, 0 ≤ act v)
    (hhv : ∀ z ∈ kids S ∪ rootKid, z ∉ rootKid ∩ kids S → act (cc z) ≤ 22925147 / 5000000)
    (hdb : ∀ z ∈ rootKid ∩ kids S, act (cc z) ≤ 45850293 / 5000000)
    (hbg : ∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → act v ≤ 1 / 5000000) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 91 / 100 * 6 ^ l.length * kapD16 ^ l.sum := by
  classical
  obtain ⟨hne, hfull, hiso, hD2, hH⟩ := h2
  have hinj : Function.Injective cc := fun _ _ h => cc_inj h
  set H := (kids S ∪ rootKid).image cc with hHdef
  set Dset := (rootKid ∩ kids S).image cc with hDdef
  set Rt := (rootKid \ kids S).image cc with hRdef
  have hcardH : H.card = (kids S ∪ rootKid).card := Finset.card_image_of_injective _ hinj
  have hcardRt : Rt.card = (rootKid \ kids S).card := Finset.card_image_of_injective _ hinj
  have hunion : (rootKid \ kids S).card + (kids S).card = (kids S ∪ rootKid).card := by
    rw [Finset.card_sdiff_add_card, Finset.union_comm]
  refine stage2_cut_K4s16 hact H Dset Rt ?_ ?_ ?_ ?_ ?_ (by rw [hcardH]; exact hH) l.sum l.length ?_
    (one_le_runs_length hne hfull hl) ?_ ?_ ?_ ?_
  · intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_inter] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · intro v hv v' hv'
    rw [hDdef, Finset.mem_image] at hv hv'
    obtain ⟨z, hz, rfl⟩ := hv
    obtain ⟨z', hz', rfl⟩ := hv'
    exact hD2 z hz z' hz'
  · intro v hv
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_sdiff] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · intro v hv hmem
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [hDdef, Finset.mem_image] at hmem
    obtain ⟨z', hz', he⟩ := hmem
    have := cc_inj he
    subst this
    rw [Finset.mem_sdiff] at hz
    rw [Finset.mem_inter] at hz'
    exact hz.2 hz'.2
  · intro r' hr'
    rw [hRdef, Finset.mem_image] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    rw [Finset.mem_sdiff] at hr
    constructor
    · intro hmem
      rw [hHdef, Finset.mem_image] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      exact (hiso r hr.1 hr.2 z hz).1 hzr
    · intro hmem
      rw [hHdef, Finset.mem_image] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      exact (hiso r hr.1 hr.2 z hz).2 hzr
  · rw [hcardH, hcardRt, runsOf_sum hfull hl]
    have := kids_card_le_runs hfull hl
    omega
  · rw [hcardRt]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) hrk
  · intro v hv hnd
    rw [hHdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    apply hhv z hz
    intro hmem
    exact hnd (Finset.mem_image.2 ⟨z, hmem, rfl⟩)
  · intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact hdb z hz
  · intro v hv
    apply hbg
    intro z hz hzv
    exact hv (Finset.mem_image.2 ⟨z, hz, hzv⟩)

/-- The window is met: the weight is `Xi`. -/
theorem xiW_eq_of_meet (Xi : ℝ) (S : Finset Site) (c1 c2 c3 c4 : ZMod 2049) (h : Meet S {c1, c2, c3, c4}) :
    xiW Xi S {c1, c2, c3, c4} = Xi := by
  rw [xiW_four]
  rw [meet_four_iff] at h
  rw [if_neg]
  rintro ⟨n1, n2, n3, n4⟩
  rcases h with h | h | h | h
  exacts [n1 h, n2 h, n3 h, n4 h]

/-- The body of `hcert` of `sliceStep_K0` for a stage-2 slice at s10 whose window is met (`As = {c1, c2, c3, c4}`,
`Meet S As`): the option A side of the min, `6 cutB <= 6 * (91 / 100) * 6 ^ runs * kappa_10 ^ card S <= Xi * listPot =
slicePot`, with no window facts. -/
theorem hcert_stage2_met_s10 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : Stage2core rootKid S) (hmeet : Meet S {c1, c2, c3, c4}) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := by
  have hkt2 : 2 * kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((2640435429 / 250000000 : ℚ) : ℝ) := by
    have h1 : ((2640435429 / 250000000 : ℚ) : ℝ) = 2 * ((132021973 / 25000000 : ℚ) : ℝ) - ((4031 / 250000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, hcut⟩ := stage2_slice_cut_K4s10 S rootKid hrk h2 l hl (hact S) hhv hdb hbg
  refine ⟨c, 0, [2047], tot_single, ?_⟩
  have hk0 : (0 : ℝ) ≤ ((kapK10 : ℚ) : ℝ) := by unfold kapK10; push_cast; norm_num
  have hsplit : (1 : ℝ) ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) := by
    exact_mod_cast one_le_splitE_single (by norm_num) (fun i => hact ∅ _)
  have hpot : slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l = 6 * ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := by
    unfold slicePot
    rw [listPot_eq_pow, xiW_eq_of_meet 6 S c1 c2 c3 c4 hmeet]
    push_cast
    ring
  have hX0 : (0 : ℚ) ≤ 6 ^ l.length * kapK10 ^ l.sum := by unfold kapK10; positivity
  have hcutQ : 6 * cutB (8628 / 100000) (actQ S) c ≤ 6 * (6 ^ l.length * kapK10 ^ l.sum) := by
    rw [kapD10_eq] at hcut
    nlinarith [hX0]
  have hcutR : 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) ≤ 6 * ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := by
    exact_mod_cast hcutQ
  have hsp0 : 0 ≤ slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l :=
    slicePot_nonneg (by norm_num) hk0 (by norm_num) S _ l
  calc min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c)
      ≤ 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) := min_le_left _ _
    _ ≤ 6 * ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := hcutR
    _ = slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := hpot.symm
    _ = 1 * slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := (one_mul _).symm
    _ ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := mul_le_mul_of_nonneg_right hsplit hsp0

/-- The body of `hcert` of `sliceStep_K0` for a stage-2 slice at s16 whose window is met (`As = {c1, c2, c3, c4}`,
`Meet S As`): the option A side of the min, `6 cutB <= 6 * (91 / 100) * 6 ^ runs * kappa_16 ^ card S <= Xi * listPot =
slicePot`, with no window facts. -/
theorem hcert_stage2_met_s16 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : Stage2core rootKid S) (hmeet : Meet S {c1, c2, c3, c4}) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := by
  have hkt2 : 2 * kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((45850293 / 5000000 : ℚ) : ℝ) := by
    have h1 : ((45850293 / 5000000 : ℚ) : ℝ) = 2 * ((22925147 / 5000000 : ℚ) : ℝ) - ((1 / 5000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, hcut⟩ := stage2_slice_cut_K4s16 S rootKid hrk h2 l hl (hact S) hhv hdb hbg
  refine ⟨c, 0, [2047], tot_single, ?_⟩
  have hk0 : (0 : ℝ) ≤ ((kapK16 : ℚ) : ℝ) := by unfold kapK16; push_cast; norm_num
  have hsplit : (1 : ℝ) ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) := by
    exact_mod_cast one_le_splitE_single (by norm_num) (fun i => hact ∅ _)
  have hpot : slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l = 6 * ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := by
    unfold slicePot
    rw [listPot_eq_pow, xiW_eq_of_meet 6 S c1 c2 c3 c4 hmeet]
    push_cast
    ring
  have hX0 : (0 : ℚ) ≤ 6 ^ l.length * kapK16 ^ l.sum := by unfold kapK16; positivity
  have hcutQ : 6 * cutB (8628 / 100000) (actQ S) c ≤ 6 * (6 ^ l.length * kapK16 ^ l.sum) := by
    rw [kapD16_eq] at hcut
    nlinarith [hX0]
  have hcutR : 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) ≤ 6 * ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := by
    exact_mod_cast hcutQ
  have hsp0 : 0 ≤ slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l :=
    slicePot_nonneg (by norm_num) hk0 (by norm_num) S _ l
  calc min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c)
      ≤ 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) := min_le_left _ _
    _ ≤ 6 * ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := hcutR
    _ = slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := hpot.symm
    _ = 1 * slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := (one_mul _).symm
    _ ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := mul_le_mul_of_nonneg_right hsplit hsp0

#print axioms stage2_cut_K4s10
#print axioms stage2_slice_cut_K4s10
#print axioms hcert_stage2_met_s10
#print axioms stage2_cut_K4s16
#print axioms hcert_stage2_met_s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
