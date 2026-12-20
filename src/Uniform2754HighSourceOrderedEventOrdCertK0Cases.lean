import Uniform2754HighSourceOrderedEventOrdLineSliceK4MetAs
import Uniform2754HighSourceOrderedEventOrdAdjRootWindow
import Uniform2754HighSourceOrderedEventOrdRootKidPair
import Uniform2754HighSourceOrderedEventOrdWindowKids
import Uniform2754HighSourceOrderedEventOrdWindowRootKid

/-!
The K = 0 split uses the parent window As to detect contact. Only the
quiet-window branch inspects the four child coordinates. The empty slice
has equality in SliceStep and needs no cut certificate.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace K0Cases

abbrev Coord := ZMod 2049

structure Geometry (rootKid : Finset Site) (As : Finset Coord) (c1 c2 c3 c4 : Coord) where
  p : Site
  r : Coord
  parent : ∀ z ∈ rootKid, ∃ b, z = step p b
  credit : ∀ x : Site, (cc x - cc p = 1023 ∨ cc x - cc p = 1024 ∨
    cc x - cc p = 1025 ∨ cc x - cc p = 1026) → cc x ∈ As
  shape : (∀ z ∈ rootKid, cc z = r + 2 ∨ cc z = r + 4) ∨
    (∀ z ∈ rootKid, cc z = r + 4 ∨ cc z = r + 6)
  first : c1 = r + 1023
  second : c2 = r + 1024
  third : c3 = r + 1025
  fourth : c4 = r + 1026

variable {rootKid S : Finset Site} {As : Finset Coord} {c1 c2 c3 c4 : Coord}

/-- Construct both instances by supplying the parent, the child offset, and the root shape. -/
def geometryOf (p : Site) (r : Coord)
    (hp : ∀ z ∈ rootKid, ∃ b, z = step p b)
    (hshape : (∀ z ∈ rootKid, cc z = r+2 ∨ cc z = r+4) ∨
      (∀ z ∈ rootKid, cc z = r+4 ∨ cc z = r+6)) :
    Geometry rootKid {cc p+1023, cc p+1024, cc p+1025, cc p+1026}
      (r+1023) (r+1024) (r+1025) (r+1026) := by
  refine ⟨p,r,hp,?_,hshape,rfl,rfl,rfl,rfl⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases hx with h | h | h | h
  · left; linear_combination h
  · right; left; linear_combination h
  · right; right; left; linear_combination h
  · right; right; right; linear_combination h

theorem Geometry.pair (g : Geometry rootKid As c1 c2 c3 c4) :
    ∃ a : Coord, ∀ z ∈ rootKid, cc z = a ∨ cc z = a + 2 := by
  rcases g.shape with h | h
  · exact ⟨g.r + 2,fun z hz => worst_values (h z hz)⟩
  · exact ⟨g.r + 4,fun z hz => hill_values (h z hz)⟩

theorem Geometry.offsets (g : Geometry rootKid As c1 c2 c3 c4) :
    ∀ z ∈ rootKid, cc z = g.r+2 ∨ cc z = g.r+4 ∨ cc z = g.r+6 := by
  intro z hz
  rcases g.shape with h | h
  · exact (h z hz).imp_right Or.inl
  · exact Or.inr (h z hz)

theorem Geometry.card (g : Geometry rootKid As c1 c2 c3 c4) : rootKid.card ≤ 2 := by
  have hs : rootKid ⊆ ({step g.p false, step g.p true} : Finset Site) := by
    intro z hz
    obtain ⟨b,rfl⟩ := g.parent z hz
    cases b <;> simp
  exact le_trans (Finset.card_le_card hs) (by
    refine le_trans (Finset.card_insert_le _ _) ?_
    simp)

theorem Geometry.isolated (g : Geometry rootKid As c1 c2 c3 c4) (hm : ¬ Meet S As) :
    ∀ r ∈ rootKid, ∀ z ∈ kids S ∪ rootKid, cc z ≠ cc r + 1 ∧ cc z ≠ cc r - 1 := by
  intro r hr z hz
  rcases Finset.mem_union.mp hz with hk | hk
  · obtain ⟨b,rfl⟩ := g.parent r hr
    have hn : ∀ e : Coord, e = 1 ∨ e = -1 → cc z ≠ cc (step g.p b) + e := by
      intro e he h
      obtain ⟨x,hx,hc⟩ := adj_root_parent_window g.p b hk e he h
      exact hm ⟨x,hx,g.credit x hc⟩
    exact ⟨hn 1 (Or.inl rfl),by rw [sub_eq_add_neg]; exact hn (-1) (Or.inr rfl)⟩
  · obtain ⟨a,ha⟩ := g.pair
    exact rootKid_not_adjacent rootKid a ha r hr z hk

/-- A non-doubled root shares a stretch with the other root. -/
def Joined (rootKid S : Finset Site) : Prop :=
  ∃ v ∈ rootKid, v ∉ kids S ∧ ∃ w ∈ rootKid, ∃ z ∈ kids S,
    (cc w = cc v + 2 ∧ cc z = cc v + 1) ∨ (cc v = cc w + 2 ∧ cc z = cc w + 1)

def Quiet (H : Finset Site) (c1 c2 c3 c4 : Coord) : Prop :=
  ∀ z ∈ H, cc z ≠ c1 ∧ cc z ≠ c2 ∧ cc z ≠ c3 ∧ cc z ≠ c4 ∧
    cc z ≠ c1-1 ∧ cc z ≠ c2-1 ∧ cc z ≠ c3-1 ∧ cc z ≠ c4-1

theorem Geometry.quiet_or_witness (g : Geometry rootKid As c1 c2 c3 c4) (S : Finset Site) :
    Quiet (kids S ∪ rootKid) c1 c2 c3 c4 ∨ HeavyWindow.Witness rootKid S := by
  have hr := rootKid_window_quiet rootKid g.r c1 c2 c3 c4 g.first g.second g.third g.fourth g.offsets
  have eq := kids_off_window_pred_iff S g.r c1 c2 c3 c4 g.first g.second g.third g.fourth
  by_cases hk : ∀ x ∈ S, cc x ≠ 1025*g.r+511 ∧ cc x ≠ 1025*g.r+512 ∧ cc x ≠ 1025*g.r+513 ∧
      cc x ≠ 1025*g.r+514 ∧ cc x ≠ 1025*g.r+1536 ∧ cc x ≠ 1025*g.r+1537 ∧ cc x ≠ 1025*g.r+1538
  · left
    intro z hz
    exact (Finset.mem_union.mp hz).elim (eq.mpr hk z) (hr z)
  · right
    apply HeavyWindow.witness_of_heavy g.r c1 c2 c3 c4 g.first g.second g.third g.fourth g.offsets
    intro h
    exact hk (eq.mp (fun z hz => h z (Finset.mem_union_left _ hz)))


def Hole (H : Finset Site) (v w : Coord) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < (w-v).val ∧ ∀ z ∈ H, cc z ≠ v + (k : Coord)

/-- The short arc has just the midpoint. The long arc contains a quiet cut. -/
theorem holes {H : Finset Site} {v w : Site} (hv : v ∈ H) (hw : w ∈ H)
    (hs : 7 * H.card < 2049) (he : cc w = cc v + 2)
    (hmid : ∀ z ∈ H, cc z ≠ cc v + 1) :
    Hole H (cc v) (cc w) ∧ Hole H (cc w) (cc v) := by
  have hc : 7 * (H.image cc).card < 2049 := by
    have := Finset.card_image_le (f := cc) (s := H)
    omega
  obtain ⟨c,_,_,h0,h1⟩ := exists_cut_K3 _ hc
  have hv' : cc v ∈ H.image cc := Finset.mem_image.mpr ⟨v,hv,rfl⟩
  have hw' : cc w ∈ H.image cc := Finset.mem_image.mpr ⟨w,hw,rfl⟩
  let k := (c - cc w).val
  have hk : k < 2049 := ZMod.val_lt _
  have e : cc w + (k : Coord) = c := by simp [k]
  have hpos : 0 < k := by
    by_contra h
    rw [show k = 0 by omega,Nat.cast_zero,add_zero] at e
    exact h0 (e ▸ hw')
  have hlt : k < 2047 := by
    by_contra h
    rcases (show k = 2047 ∨ k = 2048 by omega) with h | h
    · rw [h,he,add_assoc,show (2 : Coord) + ((2047 : ℕ) : Coord) = 0 by decide,add_zero] at e
      exact h0 (e ▸ hv')
    · rw [h] at e
      have eq : c+1 = cc w := by
        rw [← e,show ((2048 : ℕ) : Coord) = -1 by decide]; ring
      exact h1 (eq.symm ▸ hw')
  constructor
  · refine ⟨1,by omega,?_,by simpa using hmid⟩
    rw [he,add_sub_cancel_left]; decide
  · refine ⟨k,hpos,?_,?_⟩
    · rw [he,show cc v - (cc v + 2) = -2 by ring,show (-(2:Coord)).val = 2047 by decide]
      exact hlt
    · intro z hz h
      rw [e] at h
      exact h0 (Finset.mem_image.mpr ⟨z,hz,h⟩)

theorem Geometry.separated (g : Geometry rootKid As c1 c2 c3 c4) (hne : S.Nonempty)
    (hf : ¬ IsFull S) (hs : 7 * (kids S ∪ rootKid).card < 2049) (hj : ¬ Joined rootKid S) :
    HeavyWindow.Core rootKid S := by
  obtain ⟨a,ha⟩ := g.pair
  refine ⟨hne,hf,?_,rootKid_doubled_pair rootKid S a ha,hs⟩
  intro v hv hvk w hw hne'
  have hv' := Finset.mem_union_right (kids S) hv
  have hw' := Finset.mem_union_right (kids S) hw
  rcases rootKid_pair rootKid a ha v hv w hw with eq | eq | eq
  · exact absurd eq.symm hne'
  · apply holes hv' hw' hs eq
    intro z hz h
    rcases Finset.mem_union.mp hz with hk | hk
    · exact hj ⟨v,hv,hvk,w,hw,z,hk,Or.inl ⟨eq,h⟩⟩
    · exact (rootKid_not_adjacent rootKid a ha v hv z hk).1 h
  · apply And.symm
    apply holes hw' hv' hs eq
    intro z hz h
    rcases Finset.mem_union.mp hz with hk | hk
    · exact hj ⟨v,hv,hvk,w,hw,z,hk,Or.inr ⟨eq,h⟩⟩
    · exact (rootKid_not_adjacent rootKid a ha w hw z hk).1 h


/-- The exact per-slice certificate consumed by sliceStep_K0. -/
def Row (k : ℚ) (actQ : Finset Site → Coord → ℚ) (As : Finset Coord)
    (c1 c2 c3 c4 : Coord) (S : Finset Site) (l : List ℕ) : Prop :=
  ∃ (c c0 : Coord) (ms : List ℕ), tot ms = 2048 ∧
    min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ))
      (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
      ((splitE (8628 / 100000) (fun j => actQ ∅ (c0 + (j : Coord))) ms 0 : ℚ) : ℝ) *
        slicePot 6 (k : ℝ) 6 S As l

/-- Dense rows have no guaranteed quiet cut. -/
def DenseRows (rootKid : Finset Site) (P : Finset Site → List ℕ → Prop) : Prop :=
  ∀ S l, runsOf S = some l → S.Nonempty → 2049 ≤ 7 * (kids S ∪ rootKid).card → P S l

/-- Only the occupied midpoint with at least one non-kid root remains here. -/
def JoinedRows (rootKid : Finset Site) (As : Finset Coord) (P : Finset Site → List ℕ → Prop) : Prop :=
  ∀ S l, runsOf S = some l → S.Nonempty → 7 * (kids S ∪ rootKid).card < 2049 →
    Meet S As → Joined rootKid S → P S l

/-- Same interface as stage2_slice_cut_K4s10T / s16T, specialized to the activity of S. -/
def TouchCut (k aK aD aB : ℚ) (rootKid : Finset Site) (actQ : Finset Site → Coord → ℚ) : Prop :=
  ∀ S l, runsOf S = some l → HeavyWindow.Core rootKid S →
    (∀ z ∈ kids S ∪ rootKid, z ∉ rootKid ∩ kids S → actQ S (cc z) ≤ aK) →
    (∀ z ∈ rootKid ∩ kids S, actQ S (cc z) ≤ aD) →
    (∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → actQ S v ≤ aB) →
    ∃ c : Coord, cutB (8628 / 100000) (actQ S) c ≤ 91 / 100 * 6 ^ l.length * k ^ l.sum

theorem exhaust (g : Geometry rootKid As c1 c2 c3 c4) (P : Finset Site → List ℕ → Prop)
    (dense : DenseRows rootKid P) (joined : JoinedRows rootKid As P)
    (first : ∀ S l, runsOf S = some l → Stage1 rootKid S → P S l)
    (quiet : ∀ S l, runsOf S = some l → Stage2 rootKid S c1 c2 c3 c4 → P S l)
    (met : ∀ S l, runsOf S = some l → Stage2core rootKid S → Meet S As → P S l)
    (heavy : ∀ S l, runsOf S = some l → HeavyWindow.Core rootKid S → HeavyWindow.Witness rootKid S → P S l)
    (touch : ∀ S l, runsOf S = some l → HeavyWindow.Core rootKid S → Meet S As → P S l)
    (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l) (hne : S.Nonempty) : P S l := by
  classical
  have hf : ¬ IsFull S := fun h => by rw [runsOf_of_full h] at hl; contradiction
  by_cases hs : 7 * (kids S ∪ rootKid).card < 2049
  · obtain ⟨a,ha⟩ := g.pair
    have hd := rootKid_doubled_pair rootKid S a ha
    by_cases hm : Meet S As
    · by_cases hi : ∀ r ∈ rootKid, r ∉ kids S → ∀ z ∈ kids S ∪ rootKid,
          cc z ≠ cc r + 1 ∧ cc z ≠ cc r - 1
      · exact met S l hl ⟨hne,hf,hi,hd,hs⟩ hm
      by_cases hj : Joined rootKid S
      · exact joined S l hl hne hs hm hj
      · exact touch S l hl (g.separated hne hf hs hj) hm
    · have hi := g.isolated hm
      by_cases hdj : Disjoint rootKid (kids S)
      · exact first S l hl ⟨hne,hf,hdj,hi,hs⟩
      have hc : Stage2core rootKid S := ⟨hne,hf,fun r hr _ => hi r hr,hd,hs⟩
      rcases g.quiet_or_witness S with hq | hw
      · exact quiet S l hl ⟨hne,hf,fun r hr _ => hi r hr,hd,hs,hq⟩
      · exact heavy S l hl (HeavyWindow.core_of_isolated hc) hw
  · exact dense S l hl hne (le_of_not_gt hs)

/-- Apply the cut machinery only to nonempty slices. The empty row is an identity. -/
theorem step {k : ℚ} (hk : 0 ≤ k) {kapt B : ℝ} {orph : Site → ℝ}
    (actQ : Finset Site → Coord → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (h : ∀ S l, runsOf S = some l → S.Nonempty → Row k actQ As c1 c2 c3 c4 S l) :
    SliceStep 6 (k : ℝ) kapt 6 (↑(8628 / 100000 : ℚ)) B As {c1,c2,c3,c4} orph rootKid curRS nxtRS := by
  classical
  let cur : RunStruct := fun S => if S.Nonempty then runsOf S else none
  have hc : ∀ S l, cur S = some l → Row k actQ As c1 c2 c3 c4 S l := by
    intro S l hl
    unfold cur at hl
    split_ifs at hl with hn
    · exact h S l hl hn
  intro S l hl
  by_cases hn : S.Nonempty
  · exact sliceStep_K0 6 k kapt 6 B (8628 / 100000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by exact_mod_cast hk) As c1 c2 c3 c4 orph rootKid cur actQ hact hA
      hc S l (by simpa only [curRS,cur,if_pos hn] using hl)
  · have hs := Finset.not_nonempty_iff_eq_empty.mp hn
    subst S
    rw [curRS_empty] at hl
    obtain rfl := Option.some.inj hl
    exact sliceStep_empty _ _ _ _ _ _ _ _ _ _ curRS _ curRS_empty

end K0Cases

open K0Cases

theorem hcert_K0_s10 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site}
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049)
    (g : Geometry rootKid As c1 c2 c3 c4)
    (dense : DenseRows rootKid (Row kapK10 actQ As c1 c2 c3 c4))
    (joined : JoinedRows rootKid As (Row kapK10 actQ As c1 c2 c3 c4))
    (touch : TouchCut kapD10 (132021973 / 25000000) (2640435429 / 250000000) (4031 / 250000000) rootKid actQ) :
    ∀ S l, runsOf S = some l → S.Nonempty → Row kapK10 actQ As c1 c2 c3 c4 S l := by
  refine exhaust g _ dense joined
    (hcert_stage1_s10 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_s10 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_met_s10As g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_heavy_s10As g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4) ?_
  intro S l hl h2 hm
  have hkt2 : 2 * kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((2640435429 / 250000000 : ℚ) : ℝ) := by
    have h1 : ((2640435429 / 250000000 : ℚ) : ℝ) = 2 * ((132021973 / 25000000 : ℚ) : ℝ) - ((4031 / 250000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c,hcut⟩ := touch S l hl h2 hhv hdb hbg
  rw [kapD10_eq] at hcut
  refine hcert_of_cut_price (by unfold kapK10; norm_num) actQ hact As c1 c2 c3 c4 S l c hcut ?_
  rw [xiW,xiInd,if_pos hm,pow_one]
  norm_num

theorem hcert_K0_s16 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site}
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049)
    (g : Geometry rootKid As c1 c2 c3 c4)
    (dense : DenseRows rootKid (Row kapK16 actQ As c1 c2 c3 c4))
    (joined : JoinedRows rootKid As (Row kapK16 actQ As c1 c2 c3 c4))
    (touch : TouchCut kapD16 (22925147 / 5000000) (45850293 / 5000000) (1 / 5000000) rootKid actQ) :
    ∀ S l, runsOf S = some l → S.Nonempty → Row kapK16 actQ As c1 c2 c3 c4 S l := by
  refine exhaust g _ dense joined
    (hcert_stage1_s16 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_s16 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_met_s16As g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_heavy_s16As g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4) ?_
  intro S l hl h2 hm
  have hkt2 : 2 * kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((45850293 / 5000000 : ℚ) : ℝ) := by
    have h1 : ((45850293 / 5000000 : ℚ) : ℝ) = 2 * ((22925147 / 5000000 : ℚ) : ℝ) - ((1 / 5000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c,hcut⟩ := touch S l hl h2 hhv hdb hbg
  rw [kapD16_eq] at hcut
  refine hcert_of_cut_price (by unfold kapK16; norm_num) actQ hact As c1 c2 c3 c4 S l c hcut ?_
  rw [xiW,xiInd,if_pos hm,pow_one]
  norm_num


#print axioms hcert_K0_s10
#print axioms hcert_K0_s16
#print axioms K0Cases.step
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
