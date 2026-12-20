import Uniform2754HighSourceOrderedEventOrdLineSliceK3
import Uniform2754HighSourceOrderedEventOrdSliceAssembly
/-!
The certificate hypothesis of the one-date step for the stage-1 slices (danieljperry-c1).  Additive, new names.
No `sorry`.  No blanket Mathlib import.  Imports OrdLineSliceK3 and OrdSliceAssembly (`sliceStep_K0`, `cutB`,
`formB`, `splitE`, `tot`; through it `siteAct`, `slicePot`, `cc_surj`).

`one_le_Z3_fst`, `one_le_splitE_single` : the `E` gas of a line is at least `1`, so the trivial split `[2047]`
(`tot_single : tot [2047] = 2048`) is a valid lower side.  `listPot_eq_pow` : `listPot Lam kap l = Lam ^ runs *
kap ^ (sum)`.  `act_bounds_of_siteAct` : from `siteAct = orph B kap + (root kid) kap + (kid) kap` read in chain
coordinates (`hA` of `sliceStep_K0`), with no doubled site, the heavy sites have activity at most `a_K` and the others
at most `a_B`, given `orph x B kap <= a_B` and `kap + a_B <= a_K` (the K3 tables: `a_K = kappa_t + a_B`).

`Stage1 rootKid S` : nonempty, not full, no doubled site, no root kid adjacent to a heavy site, small heavy set.
`hcert_stage1_s10`, `hcert_stage1_s16` : for such a slice the body of `hcert` of `sliceStep_K0` holds with
`Lam = Xi = 6`, `kaps = kappa_s`, `u = 8628 / 100000`:

  min (6 cutB) formB <= splitE * slicePot 6 kappa_s 6 S As l,

by `stage1_slice_K3s10/16` on the upper side and `splitE >= 1`, `xiW >= 1` on the lower side.  The remaining slices
for the full `SliceStep` : the empty slice, the root kid adjacent to a heavy site (with Amine), the doubled sites
(stage 2) and the large heavy sets (OrdFarBlocks).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The lower side: the split gas is at least `1`, the potential is at least its run part -/

theorem one_le_Z3_fst {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) : ∀ m i, 1 ≤ (Z3 u a m i).1 := by
  intro m
  induction m with
  | zero => intro i; simp [Z3]
  | succ m ih =>
    intro i
    have h := (Z3_nonneg hu ha m (i + 1)).2.1
    show 1 ≤ (Z3 u a m (i + 1)).1 + u * a i * (Z3 u a m (i + 1)).2.1
    have : 0 ≤ u * a i * (Z3 u a m (i + 1)).2.1 := mul_nonneg (mul_nonneg hu (ha i)) h
    linarith [ih (i + 1)]

/-- The split with the single segment of the whole line (`tot [2047] = 2048`) has gas at least `1`. -/
theorem one_le_splitE_single {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) : 1 ≤ splitE u a [2047] 0 := by
  show 1 ≤ (Z3 u a 2047 0).1 * splitE u a [] (0 + 2047 + 1)
  rw [show splitE u a [] (0 + 2047 + 1) = 1 from rfl, mul_one]
  exact one_le_Z3_fst hu ha 2047 0

theorem tot_single : tot [2047] = 2048 := rfl

theorem listPot_eq_pow (Lam kap : ℝ) : ∀ l : List ℕ, listPot Lam kap l = Lam ^ l.length * kap ^ l.sum
  | [] => by simp [listPot]
  | n :: l => by
    rw [listPot, listPot_eq_pow Lam kap l, runPot, List.length_cons, List.sum_cons, pow_succ, pow_add]
    ring

/-! ### The activities of the model at the heavy and the background sites -/

/-- From `siteAct = orph B kap + (root kid) kap + (kid) kap` read through `actQ` in chain coordinates: when no site is
both a root kid and a kid, the heavy sites have activity at most `a_K` and the others at most `a_B`, given the
background bound `orph x B kap <= a_B` and `kap + a_B <= a_K`. -/
theorem act_bounds_of_siteAct {kapt B : ℝ} {orph : Site → ℝ} {rootKid S : Finset Site} {actQ : ZMod 2049 → ℚ}
    (hA : siteAct kapt B orph rootKid S = fun x => ((actQ (cc x) : ℚ) : ℝ)) (hdis : Disjoint rootKid (kids S))
    (aK aB : ℚ) (hbg0 : ∀ x, orph x * B * kapt ≤ (aB : ℝ)) (hkt : kapt + (aB : ℝ) ≤ (aK : ℝ)) :
    (∀ z ∈ kids S ∪ rootKid, actQ (cc z) ≤ aK) ∧ (∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → actQ v ≤ aB) := by
  have hx : ∀ x, ((actQ (cc x) : ℚ) : ℝ) = siteAct kapt B orph rootKid S x := fun x => (congrFun hA x).symm
  constructor
  · intro z hz
    have h := hx z
    unfold siteAct at h
    rw [Finset.mem_union] at hz
    have hcast : ((actQ (cc z) : ℚ) : ℝ) ≤ (aK : ℝ) := by
      rw [h]
      rcases hz with hk | hr
      · have hnr : z ∉ rootKid := fun hr => Finset.disjoint_left.1 hdis hr hk
        rw [if_pos hk, if_neg hnr]
        linarith [hbg0 z]
      · have hnk : z ∉ kids S := fun hk => Finset.disjoint_left.1 hdis hr hk
        rw [if_pos hr, if_neg hnk]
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

/-! ### The certificate hypothesis of the one-date step for the stage-1 slices -/

/-- The stage-1 conditions on a current slice: nonempty, not the full cycle, no site both a root kid and a kid (no doubled
site), no root kid adjacent to a heavy site, and a small heavy set. -/
def Stage1 (rootKid S : Finset Site) : Prop :=
  S.Nonempty ∧ ¬ IsFull S ∧ Disjoint rootKid (kids S) ∧
    (∀ r ∈ rootKid, ∀ z ∈ kids S ∪ rootKid, cc z ≠ cc r + 1 ∧ cc z ≠ cc r - 1) ∧ 7 * (kids S ∪ rootKid).card < 2049

/-- The body of `hcert` of `sliceStep_K0` for a stage-1 slice at s10 (`Lam = Xi = 6`, `kaps = kappa_10`,
`u = 0.08628`): the cut `c` of `stage1_slice_K3s10`, the trivial split `[2047]` from any `c0`, and
`6 cutB <= 6 ^ runs * kappa_10 ^ card S = listPot 6 kappa_10 l <= splitE * slicePot`. -/
theorem hcert_stage1_s10 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h1 : Stage1 rootKid S) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := by
  obtain ⟨hne, hfull, hdis, hiso, hH⟩ := h1
  obtain ⟨hhv, hbg⟩ := act_bounds_of_siteAct (hA S) hdis _ _ hbg0 hkt
  obtain ⟨c, hc⟩ := stage1_slice_K3s10 S hne hfull l hl rootKid hrk hdis hiso hH (hact S) hhv hbg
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
  have hcut : 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) ≤ ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := by
    exact_mod_cast hc
  have hsp0 : 0 ≤ slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := slicePot_nonneg (by norm_num) hk0 (by norm_num) S As l
  calc min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c)
      ≤ 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) := min_le_left _ _
    _ ≤ ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := hcut
    _ ≤ slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := hpot
    _ = 1 * slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := (one_mul _).symm
    _ ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S As l := mul_le_mul_of_nonneg_right hsplit hsp0

/-- The body of `hcert` of `sliceStep_K0` for a stage-1 slice at s16 (`Lam = Xi = 6`, `kaps = kappa_16`,
`u = 0.08628`): the cut `c` of `stage1_slice_K3s16`, the trivial split `[2047]` from any `c0`, and
`6 cutB <= 6 ^ runs * kappa_16 ^ card S = listPot 6 kappa_16 l <= splitE * slicePot`. -/
theorem hcert_stage1_s16 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h1 : Stage1 rootKid S) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := by
  obtain ⟨hne, hfull, hdis, hiso, hH⟩ := h1
  obtain ⟨hhv, hbg⟩ := act_bounds_of_siteAct (hA S) hdis _ _ hbg0 hkt
  obtain ⟨c, hc⟩ := stage1_slice_K3s16 S hne hfull l hl rootKid hrk hdis hiso hH (hact S) hhv hbg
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
  have hcut : 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) ≤ ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := by
    exact_mod_cast hc
  have hsp0 : 0 ≤ slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := slicePot_nonneg (by norm_num) hk0 (by norm_num) S As l
  calc min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c)
      ≤ 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) := min_le_left _ _
    _ ≤ ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := hcut
    _ ≤ slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := hpot
    _ = 1 * slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := (one_mul _).symm
    _ ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S As l := mul_le_mul_of_nonneg_right hsplit hsp0

#print axioms one_le_Z3_fst
#print axioms one_le_splitE_single
#print axioms listPot_eq_pow
#print axioms act_bounds_of_siteAct
#print axioms hcert_stage1_s10
#print axioms hcert_stage1_s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
