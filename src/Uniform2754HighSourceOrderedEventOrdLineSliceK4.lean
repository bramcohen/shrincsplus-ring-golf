import Uniform2754HighSourceOrderedEventOrdLineStage2K4
import Uniform2754HighSourceOrderedEventOrdLineWireK3
import Uniform2754HighSourceOrderedEventOrdLineSliceK3
/-!
Stage 2 of the one-date step on a slice: the certificate hypothesis of `sliceStep_K0` for the doubled rows
(danieljperry-c1).
DRAFT, checked standalone (not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.
Imports OrdLineStage2K4 (`stage2_K4s10/16`), OrdLineWireK3 (`one_le_splitE_single`, `tot_single`, `listPot_eq_pow`) and
OrdLineSliceK3 (`kids_card_le_runs`, `one_le_runs_length`).

`act_bounds_of_siteAct2`: the activities of a slice with doubled sites from `siteAct`: a root kid that is also a kid
carries at most `2 kapt + a_B`, any other heavy site at most `kapt + a_B`, the rest at most `a_B`.  `Stage2 rootKid S
c1 c2 c3 c4`: nonempty, not full, every root kid that is not a kid is isolated, the doubled root kids pairwise at chain
distance `0` or `2`, `7 card H < 2049`, and the window sites `c_k` and their predecessors `c_k - 1` off the heavy set.
`stage2_slice_K4s10/16`: the line lemma in chain coordinates (`H = cc (kids S ∪ rootKid)`, `Dset = cc (rootKid ∩ kids S)`,
`Rt = cc (rootKid \ kids S)`).  `hcert_stage2_s10/16`: the body of `hcert` of `sliceStep_K0` for a stage-2 slice, the
form (b) side of the min: `formB <= 91 / 100 * 6 ^ runs * kappa ^ card S <= listPot <= splitE * slicePot`, for any
region `As` (no case split on the window: the forced terms are small because the window sites are quiet).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The activities of a stage-2 slice from `siteAct` -/

/-- The activity bounds of a slice with doubled sites: a root kid that is also a kid carries `2 kapt + a_B <= a_D`, any
other heavy site `kapt + a_B <= a_K`, the rest `a_B`. -/
theorem act_bounds_of_siteAct2 {kapt B : ℝ} {orph : Site → ℝ} {rootKid S : Finset Site} {actQ : ZMod 2049 → ℚ}
    (hA : siteAct kapt B orph rootKid S = fun x => ((actQ (cc x) : ℚ) : ℝ))
    (aK aD aB : ℚ) (hbg0 : ∀ x, orph x * B * kapt ≤ (aB : ℝ)) (hkt : kapt + (aB : ℝ) ≤ (aK : ℝ))
    (hkt2 : 2 * kapt + (aB : ℝ) ≤ (aD : ℝ)) :
    (∀ z ∈ kids S ∪ rootKid, z ∉ rootKid ∩ kids S → actQ (cc z) ≤ aK) ∧
      (∀ z ∈ rootKid ∩ kids S, actQ (cc z) ≤ aD) ∧
      (∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → actQ v ≤ aB) := by
  have hx : ∀ x, ((actQ (cc x) : ℚ) : ℝ) = siteAct kapt B orph rootKid S x := fun x => (congrFun hA x).symm
  refine ⟨?_, ?_, ?_⟩
  · intro z hz hnd
    have h := hx z
    unfold siteAct at h
    rw [Finset.mem_union] at hz
    rw [Finset.mem_inter] at hnd
    have hcast : ((actQ (cc z) : ℚ) : ℝ) ≤ (aK : ℝ) := by
      rw [h]
      rcases hz with hk | hr
      · have hnr : z ∉ rootKid := fun hr => hnd ⟨hr, hk⟩
        rw [if_pos hk, if_neg hnr]
        linarith [hbg0 z]
      · have hnk : z ∉ kids S := fun hk => hnd ⟨hr, hk⟩
        rw [if_pos hr, if_neg hnk]
        linarith [hbg0 z]
    exact_mod_cast hcast
  · intro z hz
    rw [Finset.mem_inter] at hz
    have h := hx z
    unfold siteAct at h
    have hcast : ((actQ (cc z) : ℚ) : ℝ) ≤ (aD : ℝ) := by
      rw [h, if_pos hz.1, if_pos hz.2]
      linarith [hbg0 z]
    exact_mod_cast hcast
  · intro v hv
    obtain ⟨x, rfl⟩ := cc_surj v
    have hnk : x ∉ kids S := fun hk => hv x (Finset.mem_union_left _ hk) rfl
    have hnr : x ∉ rootKid := fun hr => hv x (Finset.mem_union_right _ hr) rfl
    have h := hx x
    unfold siteAct at h
    rw [if_neg hnr, if_neg hnk, add_zero, add_zero] at h
    have hcast : ((actQ (cc x) : ℚ) : ℝ) ≤ (aB : ℝ) := by rw [h]; exact hbg0 x
    exact_mod_cast hcast

/-! ### The stage-2 conditions on a slice -/

/-- The stage-2 conditions on a current slice with the window `c1 .. c4`: nonempty, not the full cycle, every root kid
that is not a kid is isolated (no heavy site adjacent in chain coordinates), the doubled root kids (root kids that are
kids) are pairwise at chain distance `0` or `2`, a small heavy set, and the window sites and their predecessors are off
the heavy set. -/
def Stage2 (rootKid S : Finset Site) (c1 c2 c3 c4 : ZMod 2049) : Prop :=
  S.Nonempty ∧ ¬ IsFull S ∧
    (∀ r ∈ rootKid, r ∉ kids S → ∀ z ∈ kids S ∪ rootKid, cc z ≠ cc r + 1 ∧ cc z ≠ cc r - 1) ∧
    (∀ r ∈ rootKid ∩ kids S, ∀ r' ∈ rootKid ∩ kids S, cc r = cc r' ∨ cc r' = cc r + 2 ∨ cc r = cc r' + 2) ∧
    7 * (kids S ∪ rootKid).card < 2049 ∧
    (∀ z ∈ kids S ∪ rootKid, cc z ≠ c1 ∧ cc z ≠ c2 ∧ cc z ≠ c3 ∧ cc z ≠ c4 ∧
      cc z ≠ c1 - 1 ∧ cc z ≠ c2 - 1 ∧ cc z ≠ c3 - 1 ∧ cc z ≠ c4 - 1)

/-- Stage 2 on a slice, s10: the line lemma `stage2_K4s10` with the heavy set, the doubled set and the isolated root kids
in chain coordinates. -/
theorem stage2_slice_K4s10 (S : Finset Site) (rootKid : Finset Site) (hrk : rootKid.card ≤ 2) (c1 c2 c3 c4 : ZMod 2049)
    (h2 : Stage2 rootKid S c1 c2 c3 c4) (l : List ℕ) (hl : runsOf S = some l) {act : ZMod 2049 → ℚ}
    (hact : ∀ v, 0 ≤ act v)
    (hhv : ∀ z ∈ kids S ∪ rootKid, z ∉ rootKid ∩ kids S → act (cc z) ≤ 132021973 / 25000000)
    (hdb : ∀ z ∈ rootKid ∩ kids S, act (cc z) ≤ 2640435429 / 250000000)
    (hbg : ∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → act v ≤ 4031 / 250000000) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 91 / 100 * 6 ^ l.length * kapD10 ^ l.sum ∧
      cutB (8628 / 100000) act c + 5 * (forcedB (8628 / 100000) act [] c1 + forcedB (8628 / 100000) act [c1] c2 +
        forcedB (8628 / 100000) act [c1, c2] c3 + forcedB (8628 / 100000) act [c1, c2, c3] c4) ≤
        91 / 100 * 6 ^ l.length * kapD10 ^ l.sum := by
  classical
  obtain ⟨hne, hfull, hiso, hD2, hH, hwin⟩ := h2
  have hinj : Function.Injective cc := fun _ _ h => cc_inj h
  set H := (kids S ∪ rootKid).image cc with hHdef
  set Dset := (rootKid ∩ kids S).image cc with hDdef
  set Rt := (rootKid \ kids S).image cc with hRdef
  have hcardH : H.card = (kids S ∪ rootKid).card := Finset.card_image_of_injective _ hinj
  have hcardRt : Rt.card = (rootKid \ kids S).card := Finset.card_image_of_injective _ hinj
  have hunion : (rootKid \ kids S).card + (kids S).card = (kids S ∪ rootKid).card := by
    rw [Finset.card_sdiff_add_card, Finset.union_comm]
  refine stage2_K4s10 hact H Dset Rt ?_ ?_ ?_ ?_ ?_ (by rw [hcardH]; exact hH) l.sum l.length ?_
    (one_le_runs_length hne hfull hl) ?_ ?_ ?_ ?_ c1 c2 c3 c4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- doubled sites are heavy
    intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_inter] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · -- the distance condition
    intro v hv v' hv'
    rw [hDdef, Finset.mem_image] at hv hv'
    obtain ⟨z, hz, rfl⟩ := hv
    obtain ⟨z', hz', rfl⟩ := hv'
    exact hD2 z hz z' hz'
  · -- the isolated root kids are heavy
    intro v hv
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_sdiff] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · -- the isolated root kids are not doubled
    intro v hv hmem
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [hDdef, Finset.mem_image] at hmem
    obtain ⟨z', hz', he⟩ := hmem
    have := cc_inj he
    subst this
    rw [Finset.mem_sdiff] at hz
    rw [Finset.mem_inter] at hz'
    exact hz.2 hz'.2
  · -- isolation
    intro r' hr'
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
  · -- the cardinality
    rw [hcardH, hcardRt, runsOf_sum hfull hl]
    have := kids_card_le_runs hfull hl
    omega
  · -- at most two isolated root kids
    rw [hcardRt]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) hrk
  · -- activities of the non-doubled heavy sites
    intro v hv hnd
    rw [hHdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    apply hhv z hz
    intro hmem
    exact hnd (Finset.mem_image.2 ⟨z, hmem, rfl⟩)
  · -- activities of the doubled sites
    intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact hdb z hz
  · -- background
    intro v hv
    apply hbg
    intro z hz hzv
    exact hv (Finset.mem_image.2 ⟨z, hz, hzv⟩)
  all_goals
    intro hmem
    rw [hHdef, Finset.mem_image] at hmem
    obtain ⟨z, hz, hzc⟩ := hmem
    have hw := hwin z hz
    first
      | exact hw.1 hzc
      | exact hw.2.1 hzc
      | exact hw.2.2.1 hzc
      | exact hw.2.2.2.1 hzc
      | exact hw.2.2.2.2.1 hzc
      | exact hw.2.2.2.2.2.1 hzc
      | exact hw.2.2.2.2.2.2.1 hzc
      | exact hw.2.2.2.2.2.2.2 hzc

theorem kapD10_eq : kapD10 = kapK10 := rfl

/-- The body of `hcert` of `sliceStep_K0` for a stage-2 slice at s10 (`Lam = Xi = 6`, `kaps = kappa_10`, `u = 0.08628`):
the cut `c` of `stage2_slice_K4s10`, the trivial split `[2047]` from any `c0`, the form (b) side of the min, and
`formB <= 91 / 100 * 6 ^ runs * kappa_10 ^ card S <= listPot 6 kappa_10 l <= splitE * slicePot`. -/
theorem hcert_stage2_s10 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : Stage2 rootKid S c1 c2 c3 c4) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := by
  have hkt2 : 2 * kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((2640435429 / 250000000 : ℚ) : ℝ) := by
    have h1 : ((2640435429 / 250000000 : ℚ) : ℝ) = 2 * ((132021973 / 25000000 : ℚ) : ℝ) - ((4031 / 250000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, -, hform⟩ := stage2_slice_K4s10 S rootKid hrk c1 c2 c3 c4 h2 l hl (hact S) hhv hdb hbg
  refine ⟨c, 0, [2047], tot_single, ?_⟩
  have hk0 : (0 : ℝ) ≤ ((kapK10 : ℚ) : ℝ) := by unfold kapK10; push_cast; norm_num
  have hsplit : (1 : ℝ) ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) := by
    exact_mod_cast one_le_splitE_single (by norm_num) (fun i => hact ∅ _)
  have hpot : ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) ≤ slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := by
    unfold slicePot
    rw [listPot_eq_pow]
    push_cast
    have hx := one_le_xiW (by norm_num : (1 : ℝ) ≤ 6) S As
    have hpos : 0 ≤ (6 : ℝ) ^ l.length * ((kapK10 : ℚ) : ℝ) ^ l.sum :=
      mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hk0 _)
    exact le_mul_of_one_le_left hpos hx
  have hX0 : (0 : ℚ) ≤ 6 ^ l.length * kapK10 ^ l.sum := by unfold kapK10; positivity
  have hformQ : cutB (8628 / 100000) (actQ S) c + 5 * (forcedB (8628 / 100000) (actQ S) [] c1 +
      forcedB (8628 / 100000) (actQ S) [c1] c2 + forcedB (8628 / 100000) (actQ S) [c1, c2] c3 +
      forcedB (8628 / 100000) (actQ S) [c1, c2, c3] c4) ≤ 6 ^ l.length * kapK10 ^ l.sum := by
    rw [kapD10_eq] at hform
    refine le_trans hform ?_
    nlinarith [hX0]
  have hformR : formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c ≤ ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := by
    unfold formB
    have := (Rat.cast_le (K := ℝ)).2 hformQ
    push_cast at this ⊢
    linarith
  have hsp0 : 0 ≤ slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := slicePot_nonneg (by norm_num) hk0 (by norm_num) S As l
  calc min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c)
      ≤ formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c := min_le_right _ _
    _ ≤ ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := hformR
    _ ≤ slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := hpot
    _ = 1 * slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := (one_mul _).symm
    _ ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := mul_le_mul_of_nonneg_right hsplit hsp0

/-- Stage 2 on a slice, s16: the line lemma `stage2_K4s16` with the heavy set, the doubled set and the isolated root kids
in chain coordinates. -/
theorem stage2_slice_K4s16 (S : Finset Site) (rootKid : Finset Site) (hrk : rootKid.card ≤ 2) (c1 c2 c3 c4 : ZMod 2049)
    (h2 : Stage2 rootKid S c1 c2 c3 c4) (l : List ℕ) (hl : runsOf S = some l) {act : ZMod 2049 → ℚ}
    (hact : ∀ v, 0 ≤ act v)
    (hhv : ∀ z ∈ kids S ∪ rootKid, z ∉ rootKid ∩ kids S → act (cc z) ≤ 22925147 / 5000000)
    (hdb : ∀ z ∈ rootKid ∩ kids S, act (cc z) ≤ 45850293 / 5000000)
    (hbg : ∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → act v ≤ 1 / 5000000) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 91 / 100 * 6 ^ l.length * kapD16 ^ l.sum ∧
      cutB (8628 / 100000) act c + 5 * (forcedB (8628 / 100000) act [] c1 + forcedB (8628 / 100000) act [c1] c2 +
        forcedB (8628 / 100000) act [c1, c2] c3 + forcedB (8628 / 100000) act [c1, c2, c3] c4) ≤
        91 / 100 * 6 ^ l.length * kapD16 ^ l.sum := by
  classical
  obtain ⟨hne, hfull, hiso, hD2, hH, hwin⟩ := h2
  have hinj : Function.Injective cc := fun _ _ h => cc_inj h
  set H := (kids S ∪ rootKid).image cc with hHdef
  set Dset := (rootKid ∩ kids S).image cc with hDdef
  set Rt := (rootKid \ kids S).image cc with hRdef
  have hcardH : H.card = (kids S ∪ rootKid).card := Finset.card_image_of_injective _ hinj
  have hcardRt : Rt.card = (rootKid \ kids S).card := Finset.card_image_of_injective _ hinj
  have hunion : (rootKid \ kids S).card + (kids S).card = (kids S ∪ rootKid).card := by
    rw [Finset.card_sdiff_add_card, Finset.union_comm]
  refine stage2_K4s16 hact H Dset Rt ?_ ?_ ?_ ?_ ?_ (by rw [hcardH]; exact hH) l.sum l.length ?_
    (one_le_runs_length hne hfull hl) ?_ ?_ ?_ ?_ c1 c2 c3 c4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- doubled sites are heavy
    intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_inter] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · -- the distance condition
    intro v hv v' hv'
    rw [hDdef, Finset.mem_image] at hv hv'
    obtain ⟨z, hz, rfl⟩ := hv
    obtain ⟨z', hz', rfl⟩ := hv'
    exact hD2 z hz z' hz'
  · -- the isolated root kids are heavy
    intro v hv
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_sdiff] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · -- the isolated root kids are not doubled
    intro v hv hmem
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [hDdef, Finset.mem_image] at hmem
    obtain ⟨z', hz', he⟩ := hmem
    have := cc_inj he
    subst this
    rw [Finset.mem_sdiff] at hz
    rw [Finset.mem_inter] at hz'
    exact hz.2 hz'.2
  · -- isolation
    intro r' hr'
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
  · -- the cardinality
    rw [hcardH, hcardRt, runsOf_sum hfull hl]
    have := kids_card_le_runs hfull hl
    omega
  · -- at most two isolated root kids
    rw [hcardRt]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) hrk
  · -- activities of the non-doubled heavy sites
    intro v hv hnd
    rw [hHdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    apply hhv z hz
    intro hmem
    exact hnd (Finset.mem_image.2 ⟨z, hmem, rfl⟩)
  · -- activities of the doubled sites
    intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact hdb z hz
  · -- background
    intro v hv
    apply hbg
    intro z hz hzv
    exact hv (Finset.mem_image.2 ⟨z, hz, hzv⟩)
  all_goals
    intro hmem
    rw [hHdef, Finset.mem_image] at hmem
    obtain ⟨z, hz, hzc⟩ := hmem
    have hw := hwin z hz
    first
      | exact hw.1 hzc
      | exact hw.2.1 hzc
      | exact hw.2.2.1 hzc
      | exact hw.2.2.2.1 hzc
      | exact hw.2.2.2.2.1 hzc
      | exact hw.2.2.2.2.2.1 hzc
      | exact hw.2.2.2.2.2.2.1 hzc
      | exact hw.2.2.2.2.2.2.2 hzc

theorem kapD16_eq : kapD16 = kapK16 := rfl

/-- The body of `hcert` of `sliceStep_K0` for a stage-2 slice at s16 (`Lam = Xi = 6`, `kaps = kappa_16`, `u = 0.08628`):
the cut `c` of `stage2_slice_K4s16`, the trivial split `[2047]` from any `c0`, the form (b) side of the min, and
`formB <= 91 / 100 * 6 ^ runs * kappa_16 ^ card S <= listPot 6 kappa_16 l <= splitE * slicePot`. -/
theorem hcert_stage2_s16 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : Stage2 rootKid S c1 c2 c3 c4) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := by
  have hkt2 : 2 * kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((45850293 / 5000000 : ℚ) : ℝ) := by
    have h1 : ((45850293 / 5000000 : ℚ) : ℝ) = 2 * ((22925147 / 5000000 : ℚ) : ℝ) - ((1 / 5000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, -, hform⟩ := stage2_slice_K4s16 S rootKid hrk c1 c2 c3 c4 h2 l hl (hact S) hhv hdb hbg
  refine ⟨c, 0, [2047], tot_single, ?_⟩
  have hk0 : (0 : ℝ) ≤ ((kapK16 : ℚ) : ℝ) := by unfold kapK16; push_cast; norm_num
  have hsplit : (1 : ℝ) ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) := by
    exact_mod_cast one_le_splitE_single (by norm_num) (fun i => hact ∅ _)
  have hpot : ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) ≤ slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := by
    unfold slicePot
    rw [listPot_eq_pow]
    push_cast
    have hx := one_le_xiW (by norm_num : (1 : ℝ) ≤ 6) S As
    have hpos : 0 ≤ (6 : ℝ) ^ l.length * ((kapK16 : ℚ) : ℝ) ^ l.sum :=
      mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hk0 _)
    exact le_mul_of_one_le_left hpos hx
  have hX0 : (0 : ℚ) ≤ 6 ^ l.length * kapK16 ^ l.sum := by unfold kapK16; positivity
  have hformQ : cutB (8628 / 100000) (actQ S) c + 5 * (forcedB (8628 / 100000) (actQ S) [] c1 +
      forcedB (8628 / 100000) (actQ S) [c1] c2 + forcedB (8628 / 100000) (actQ S) [c1, c2] c3 +
      forcedB (8628 / 100000) (actQ S) [c1, c2, c3] c4) ≤ 6 ^ l.length * kapK16 ^ l.sum := by
    rw [kapD16_eq] at hform
    refine le_trans hform ?_
    nlinarith [hX0]
  have hformR : formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c ≤ ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := by
    unfold formB
    have := (Rat.cast_le (K := ℝ)).2 hformQ
    push_cast at this ⊢
    linarith
  have hsp0 : 0 ≤ slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := slicePot_nonneg (by norm_num) hk0 (by norm_num) S As l
  calc min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c)
      ≤ formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c := min_le_right _ _
    _ ≤ ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := hformR
    _ ≤ slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := hpot
    _ = 1 * slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := (one_mul _).symm
    _ ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := mul_le_mul_of_nonneg_right hsplit hsp0

#print axioms act_bounds_of_siteAct2
#print axioms stage2_slice_K4s10
#print axioms hcert_stage2_s10
#print axioms stage2_slice_K4s16
#print axioms hcert_stage2_s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
