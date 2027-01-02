import Uniform2752FinalPProductRankBridge5

/-!
Statement and proofs; built by the lead before landing.

Port of part 6 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 3037-3807):
true rank-bin counts and the 8-mask inclusion-exclusion (carbon §4e, first half). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
`Uniform2752FinalPProductRankCertDefs`. Zero open inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product.RankCert

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open scoped Classical BigOperators

private local instance kindFiniteV2 : Fintype Reentry.Paired.ChainHistory.Kind :=
  ⟨{.center, .one, .two, .fresh, .older, .free}, fun c => by cases c <;> simp⟩

/-! #### Connecting `combineRolePoly` + `accumCorners` to `Pick u b s P` Counts -/

/-- Count of `.send` runs (`Run.wide = true`) in a run tuple. -/
def wideCount {J : Type} [Fintype J] (rn : J → Reentry.Run) : ℕ :=
  (Finset.univ.filter fun x : J => (rn x).wide = true).card

/-- Exact integer numerator of retained outcomes in send-shifted rank bin `β ∈ 0..15`. -/
noncomputable def trueBin {H : Type} [Fintype H] [DecidableEq H]
    (u b : ℕ) (s : H → Reentry.Paired.ChainHistory.Kind) (P : Finset H)
    (sw sh_bool : Bool) (d : Fin 4) (ea eb β : ℕ) : ℕ :=
  let N := Paths.radix b
  ∑ p : Reentry.ChainBins.Group.Pick u b s P,
    if Uniform2754.ChainActive.counts p .two = ea ∧
       Uniform2754.ChainActive.counts p .one = eb ∧
       Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p) then
      ∑ z : ↥P → Fin N,
        Uniform2754.ChainActive.mass p sw sh_bool d *
          (∑ jb ∈ Finset.range 12,
            if jb + wideCount (Uniform2754.ChainActive.runs p) = β then
              Short2755.Primary.RootGame.Alias29.bin N
                (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb
            else 0)
    else 0

/-- Exact integer numerator of unretained (`flat`) outcomes across all 12 bins (`2048 * F`). -/
noncomputable def trueFlat {H : Type} [Fintype H] [DecidableEq H]
    (u b : ℕ) (s : H → Reentry.Paired.ChainHistory.Kind) (P : Finset H)
    (sw sh_bool : Bool) (d : Fin 4) (ea eb : ℕ) : ℕ :=
  let N := Paths.radix b
  ∑ p : Reentry.ChainBins.Group.Pick u b s P,
    if Uniform2754.ChainActive.counts p .two = ea ∧
       Uniform2754.ChainActive.counts p .one = eb ∧
       ¬ Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p) then
      ∑ z : ↥P → Fin N,
        Uniform2754.ChainActive.mass p sw sh_bool d *
          (2048 * Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z)
    else 0

/-- Total integer numerator `trueFlat + ∑_{β < 16} trueBin β`. -/
noncomputable def trueTotal {H : Type} [Fintype H] [DecidableEq H]
    (u b : ℕ) (s : H → Reentry.Paired.ChainHistory.Kind) (P : Finset H)
    (sw sh_bool : Bool) (d : Fin 4) (ea eb : ℕ) : ℕ :=
  trueFlat u b s P sw sh_bool d ea eb +
    ∑ β ∈ Finset.range 16, trueBin u b s P sw sh_bool d ea eb β

theorem wideCount_le_entrants {H : Type} [Fintype H] [DecidableEq H]
    {u b : ℕ} {s : H → Reentry.Paired.ChainHistory.Kind} {P : Finset H}
    (p : Reentry.ChainBins.Group.Pick u b s P)
    {k' m : ℕ} (hn : Uniform2754.ChainActive.centers s P = k') (hm : P.card = k' + m) :
    wideCount (Uniform2754.ChainActive.runs p) ≤ m := by
  have hsub : (Finset.univ.filter fun x : ↥P => (Uniform2754.ChainActive.runs p x).wide = true) ⊆
      (Finset.univ.filter fun x : ↥P => ¬ s x.val = .center) := by
    intro x hx
    have hw : (Uniform2754.ChainActive.runs p x).wide = true := (mem_filter_iff.mp hx).2
    refine mem_filter_iff.mpr ⟨Finset.mem_univ x, fun hcen => ?_⟩
    have hmem : Reentry.ChainBins.Group.emit p x ∈ Reentry.ChainBins.choices u b (s x.val) :=
      List.get_mem ..
    rw [hcen] at hmem
    unfold Reentry.ChainBins.choices at hmem
    rw [if_pos rfl] at hmem
    obtain ⟨rn, hrn, heq⟩ := List.mem_map.mp hmem
    rw [rootRuns_list_eq] at hrn
    have hrun : Uniform2754.ChainActive.runs p x = rn := by
      unfold Uniform2754.ChainActive.runs
      rw [← heq]
      try rfl
    rw [hrun] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrn
    rcases hrn with rfl | rfl | rfl | rfl | rfl <;> simp [Reentry.Run.wide] at hw
  have hcard : (Finset.univ.filter fun x : ↥P => ¬ s x.val = .center).card = m := by
    have z := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x : ↥P => s x.val = .center)
    unfold Uniform2754.ChainActive.centers at hn
    rw [hn, Finset.card_univ, Fintype.card_coe, hm] at z
    omega
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem trueTotal_eq_all_picks {H : Type} [Fintype H] [DecidableEq H]
    {u b : ℕ} {s : H → Reentry.Paired.ChainHistory.Kind} {P : Finset H}
    (sw sh_bool : Bool) (d : Fin 4)
    {k' m : ℕ} (hn : Uniform2754.ChainActive.centers s P = k')
    (hm : P.card = k' + m) (hm4 : m ≤ 4) (ea eb : ℕ) :
    let N := Paths.radix b
    trueTotal u b s P sw sh_bool d ea eb =
      ∑ p : Reentry.ChainBins.Group.Pick u b s P,
        if Uniform2754.ChainActive.counts p .two = ea ∧
           Uniform2754.ChainActive.counts p .one = eb then
          ∑ z : ↥P → Fin N,
            Uniform2754.ChainActive.mass p sw sh_bool d *
              (∑ jb ∈ Finset.range 12,
                Short2755.Primary.RootGame.Alias29.bin N
                  (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb)
        else 0 := by
  intro N
  unfold trueTotal trueFlat trueBin
  rw [Finset.sum_comm (s := Finset.range 16), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hab : Uniform2754.ChainActive.counts p .two = ea ∧
      Uniform2754.ChainActive.counts p .one = eb
  · by_cases hret : Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p)
    · rw [if_neg (fun h => h.2.2 hret), zero_add, if_pos hab]
      have h3 : _ ∧ _ ∧ _ := ⟨hab.1, hab.2, hret⟩
      rw [Finset.sum_congr rfl (fun β _ => if_pos h3)]
      rw [Finset.sum_comm (s := Finset.range 16)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
      refine congrArg (Uniform2754.ChainActive.mass p sw sh_bool d * ·) ?_
      rw [Finset.sum_comm (s := Finset.range 16)]
      refine Finset.sum_congr rfl fun jb hjb => ?_
      have hjb_lt : jb < 12 := Finset.mem_range.mp hjb
      have hw_le : wideCount (Uniform2754.ChainActive.runs p) ≤ 4 :=
        (wideCount_le_entrants p hn hm).trans hm4
      have hβ : jb + wideCount (Uniform2754.ChainActive.runs p) ∈ Finset.range 16 :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (jb + wideCount (Uniform2754.ChainActive.runs p))]
      · exact if_pos rfl
      · intro β _ hne; exact if_neg (Ne.symm hne)
      · intro hna; exact (hna hβ).elim
    · have h3 : _ ∧ _ ∧ _ := ⟨hab.1, hab.2, hret⟩
      rw [if_pos h3, Finset.sum_congr rfl (fun β _ => if_neg (fun h => hret h.2.2)),
        Finset.sum_const_zero, add_zero, if_pos hab]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [bin_sum_eq_2048_mul (Paths.limits b).1 (Paths.limits b).2
        (Uniform2754.ChainActive.bounded (Uniform2754.ChainActive.runs p) z)]
  · rw [if_neg (fun h => hab ⟨h.1, h.2.1⟩),
      Finset.sum_congr rfl (fun β _ => if_neg (fun h => hab ⟨h.1, h.2.1⟩)),
      Finset.sum_const_zero, if_neg hab, add_zero]

/-- Sector mode relation matching the 5 cases of the Selection/Row/Weight table. -/
def RoleModeMatch {H : Type} (A W L : Finset H) (outR : ℕ) (sw sh_bool : Bool) : Prop :=
  (outR = 0 ∧ sw = false ∧ sh_bool = false) ∨
  (outR = 1 ∧ sw = true ∧ sh_bool = false ∧ A = ∅ ∧ W.card = 1 ∧ L = ∅) ∨
  (outR = 2 ∧ sw = false ∧ sh_bool = true ∧ L.card = 1)

theorem combineRolePoly_corner_eq_picks {H : Type} [Fintype H] [DecidableEq H]
    {u b : ℕ} (hu : u = 16 ∨ u = 32) (hb : b < 11)
    (s : H → Reentry.Paired.ChainHistory.Kind)
    {A W L : Finset H}
    (hA : A ⊆ Reentry.ChainBins.Group.pool s .free)
    (hW : W ⊆ Reentry.ChainBins.Group.pool s .older)
    (hL : L ⊆ Reentry.ChainBins.Group.pool s .fresh)
    {outR : ℕ} {sw sh_bool : Bool} (hmode : RoleModeMatch A W L outR sw sh_bool)
    (hkm : Reentry.Paired.ChainHistory.population s .center + (A.card + W.card + L.card) ≤ 8)
    (hrole : if shapeOf u b < 4 ∨ A.card + W.card + L.card = 0 then outR = 0 else outR < 3)
    (d : Fin 4)
    {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ Paths.cap b + 1) (h1 : x1 ≤ Paths.cap b + 1)
    (h2 : x2 ≤ Paths.cap b + 1) (h3 : x3 ≤ Paths.cap b + 1)
    (pr : ℤ × ℤ) {mask : ℕ}
    (hm : mask = 0 ∨ mask = 2 ∨ mask = 4 ∨ mask = 6 ∨
          mask = 8 ∨ mask = 10 ∨ mask = 12 ∨ mask = 14)
    (zVal : ℤ) {ea eb : ℕ} (heb16 : eb < 16) :
    let sh := shapeOf u b
    let N := Paths.radix b
    let st := Reentry.starts u b
    let T := Paths.cap b + 1
    let ct := buildCum4 (Paths.cap b) (peelWords (Paths.lookup b) N)
    let pt := mkCornerAt ct T x0 x1 x2 x3 pr
    let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ A.card + W.card + L.card)
    let k' := Reentry.Paired.ChainHistory.population s .center
    let m := A.card + W.card + L.card
    let res := slotPolysCorner N st pt mask zVal
    let cTri := res.1
    let fTri := res.2.1
    let sl := res.2.2
    let bs := buildBases useMarked m fTri sl
    let rRaw := if outR = 0 then 0 else if outR = 1 then 1 else 2 + d.val
    let P := Reentry.ChainBins.Group.roster s A W L
    evalPolyAB
      (combineRolePoly rRaw
        (powTri k' cTri.1 cTri.2.1 cTri.2.2 (bs.getD 0 []))
        (powTri k' cTri.1 cTri.2.1 cTri.2.2 (bs.getD 1 []))
        (powTri k' cTri.1 cTri.2.1 cTri.2.2 (bs.getD 2 []))
        (powTri k' cTri.1 cTri.2.1 cTri.2.2 (bs.getD 3 []))
        (powTri k' cTri.1 cTri.2.1 cTri.2.2 (bs.getD 4 [])))
      (16 * ea + eb) =
    ∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
      if Reentry.Paired.ChainHistory.population y .two = ea ∧
         Reentry.Paired.ChainHistory.population y .one = eb then
        ∏ x : ↥P,
          ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
            (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
              (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
              (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
            entryChargeZ (maskSet mask) zVal (s x.val)
              (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
              (y x) (Uniform2754.ChainActive.move opt)
      else 0 := by
  intro sh N st T ct pt useMarked k' m res cTri fTri sl bs rRaw P
  let Cset := Reentry.ChainBins.Group.pool s .center
  have hdisj_pool : ∀ {B C : Finset H} {k1 k2 : Reentry.Paired.ChainHistory.Kind},
      B ⊆ Reentry.ChainBins.Group.pool s k1 →
      C ⊆ Reentry.ChainBins.Group.pool s k2 → k1 ≠ k2 → Disjoint B C :=
    fun hb1 hc1 hne => Finset.disjoint_left.mpr fun _ gx gy =>
      hne (((mem_filter_iff.mp (hb1 gx)).2).symm.trans (mem_filter_iff.mp (hc1 gy)).2)
  have hC_card : Cset.card = k' := rfl
  let triActual (x : H) : ℤ × ℤ × ℤ :=
    if s x = .center then cTri
    else
      let prof := fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x) j
      ((prof 0 : ℤ) * sl.1.1 + (prof 1 : ℤ) * sl.2.1.1 +
        (prof 2 : ℤ) * sl.2.2.1.1 + (prof 3 : ℤ) * sl.2.2.2.1,
       (prof 0 : ℤ) * sl.1.2.1 + (prof 1 : ℤ) * sl.2.1.2.1 +
        (prof 2 : ℤ) * sl.2.2.1.2.1 + (prof 3 : ℤ) * sl.2.2.2.2.1,
       (prof 0 : ℤ) * sl.1.2.2 + (prof 1 : ℤ) * sl.2.1.2.2 +
        (prof 2 : ℤ) * sl.2.2.1.2.2 + (prof 3 : ℤ) * sl.2.2.2.2.2)
  have h1helper : ∀ (x : ↥P) (yx : Reentry.Paired.ChainHistory.Kind),
      (∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
        (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
          (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
          (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
        entryChargeZ (maskSet mask) zVal (s x.val)
          (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
          yx (Uniform2754.ChainActive.move opt)) =
      triAt (triActual x.val) yx := by
    intro x yx
    by_cases hcen : s x.val = .center
    · dsimp only [triActual]
      rw [if_pos hcen, hcen]
      have hex_cen : (fun j => Uniform2754.ChainActive.extra sw sh_bool d .center j) =
          fun _ => 1 := rfl
      rw [hex_cen]
      exact slotPolysCorner_center_eq u b h0 h1 h2 h3 pr hm zVal yx
    · dsimp only [triActual]
      rw [if_neg hcen]
      exact slotPolysCorner_entrant_eq hu hb h0 h1 h2 h3 pr hm zVal hcen _ yx
  have hrhs_eq :
      (∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
        if Reentry.Paired.ChainHistory.population y .two = ea ∧
           Reentry.Paired.ChainHistory.population y .one = eb then
          ∏ x : ↥P,
            ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
              (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
                (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
              entryChargeZ (maskSet mask) zVal (s x.val)
                (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                (y x) (Uniform2754.ChainActive.move opt)
        else 0) =
      subsetTriSum P triActual ea eb := by
    rw [subsetTriSum_eq_coe_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · exact Finset.prod_congr rfl fun x _ => h1helper x (y x)
    · rfl
  rw [hrhs_eq]
  have hm_mark : useMarked = true → 1 ≤ m := fun h =>
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  obtain ⟨_, _, hbs0, hbs_marked⟩ := buildBases_spec useMarked m hm_mark fTri sl
  have hfTri_eq : fTri =
      (1 * sl.1.1 + 1 * sl.2.1.1 + 1 * sl.2.2.1.1 + 1 * sl.2.2.2.1,
       1 * sl.1.2.1 + 1 * sl.2.1.2.1 + 1 * sl.2.2.1.2.1 + 1 * sl.2.2.2.2.1,
       1 * sl.1.2.2 + 1 * sl.2.1.2.2 + 1 * sl.2.2.1.2.2 + 1 * sl.2.2.2.2.2) := by
    dsimp only [fTri, sl, res]; unfold slotPolysCorner; simp
  rcases hmode with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hAe, hW1, hLe⟩ | ⟨rfl, rfl, rfl, hL1⟩
  · -- Case `outR = 0`: ordinary row `b0`
    rw [evalPolyAB_combineRolePoly, show rRaw = 0 from rfl, if_pos rfl, hbs0]
    let Eset := A ∪ W ∪ L
    have hE_card : Eset.card = m := by
      rw [Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.mpr ⟨hdisj_pool hA hL (by decide), hdisj_pool hW hL (by decide)⟩),
        Finset.card_union_of_disjoint (hdisj_pool hA hW (by decide))]
    have hdisj_EC : Disjoint Eset Cset :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hdisj_pool hA (Finset.Subset.refl _) (by decide),
           hdisj_pool hW (Finset.Subset.refl _) (by decide)⟩,
         hdisj_pool hL (Finset.Subset.refl _) (by decide)⟩
    have hE_tri : ∀ x ∈ Eset, triActual x = fTri := by
      intro x hx
      dsimp only [triActual]
      rcases Finset.mem_union.mp hx with hxAW | hxL
      · rcases Finset.mem_union.mp hxAW with hxA | hxW
        · have hsx : s x = .free := (mem_filter_iff.mp (hA hxA)).2
          rw [hsx, if_neg (by decide)]; exact hfTri_eq.symm
        · have hsx : s x = .older := (mem_filter_iff.mp (hW hxW)).2
          rw [hsx, if_neg (by decide), hfTri_eq]
          simp only [Uniform2754.ChainActive.extra, Bool.false_eq_true, false_and, if_false,
            Nat.cast_one]
      · have hsx : s x = .fresh := (mem_filter_iff.mp (hL hxL)).2
        rw [hsx, if_neg (by decide)]
        exact hfTri_eq.symm
    have hC_tri : ∀ x ∈ Cset, triActual x = cTri := by
      intro x hx
      dsimp only [triActual]
      rw [if_pos (mem_filter_iff.mp hx).2]
    obtain ⟨hdegE, hevE⟩ := subsetTriSum_union_const triActual fTri Eset ∅ (p₀ := [(0, 1)])
      (Finset.disjoint_empty_left Eset) (by rw [Finset.card_empty, hE_card]; omega)
      hE_tri (by simpa using polyDeg_unit)
      (fun a1 b1 _ => (subsetTriSum_empty triActual a1 b1).symm)
    rw [Finset.empty_union] at hevE
    simp only [Finset.card_empty, zero_add] at hdegE
    rw [← hE_card]
    obtain ⟨_, hevEC⟩ := subsetTriSum_union_const triActual cTri Cset Eset
      hdisj_EC (by rw [hE_card, hC_card]; omega) hC_tri hdegE hevE
    rw [← hC_card, hevEC ea eb heb16]
    have hunion : Eset ∪ Cset = P := by
      dsimp only [Eset, P, Cset]; unfold Reentry.ChainBins.Group.roster
      ext x; simp only [Finset.mem_union]; tauto
    rw [hunion]
  · -- Case `outR = 1`: marked older (`A = ∅, W = {x★}, L = ∅`, `m = 1`, `4 ≤ sh`)
    have hm_eq1 : m = 1 := by dsimp only [m]; rw [hAe, hLe, hW1]; simp
    have hsh4 : 4 ≤ sh := by
      by_contra hlt4
      have : (1 : ℕ) = 0 := by
        rw [if_pos (Or.inl (Nat.lt_of_not_le hlt4))] at hrole
        exact hrole
      omega
    have hum : useMarked = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hsh4, decide_eq_true (by omega)⟩
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hbs_marked hum
    obtain ⟨x_star, hx_star⟩ := Finset.card_eq_one.mp hW1
    have hs_star : s x_star = .older :=
      (mem_filter_iff.mp (hW (hx_star ▸ Finset.mem_singleton_self x_star))).2
    have hC_not : x_star ∉ Cset := fun hc => by
      have : s x_star = .center := (mem_filter_iff.mp hc).2
      rw [hs_star] at this; cases this
    have hP_eq : P = insert x_star Cset := by
      dsimp only [P, Cset]; unfold Reentry.ChainBins.Group.roster
      rw [hAe, hLe, hx_star]
      ext x; simp [Finset.mem_insert, Or.comm]
    let triSlot (sl_i : ℤ × ℤ × ℤ) (x : H) : ℤ × ℤ × ℤ :=
      if x = x_star then sl_i else cTri
    have hslot_ev : ∀ (sl_i : ℤ × ℤ × ℤ),
        evalPolyAB (powTri k' cTri.1 cTri.2.1 cTri.2.2
          (mulTri (powTri (m - 1) fTri.1 fTri.2.1 fTri.2.2 [(0, 1)])
            sl_i.1 sl_i.2.1 sl_i.2.2)) (16 * ea + eb) =
        subsetTriSum (insert x_star Cset) (triSlot sl_i) ea eb := by
      intro sl_i
      rw [hm_eq1, Nat.sub_self]
      change evalPolyAB (powTri k' cTri.1 cTri.2.1 cTri.2.2
          (mulTri [(0, 1)] sl_i.1 sl_i.2.1 sl_i.2.2)) (16 * ea + eb) = _
      have h1_ev : ∀ a1 b1, b1 < 16 →
          evalPolyAB (mulTri [(0, 1)] sl_i.1 sl_i.2.1 sl_i.2.2) (16 * a1 + b1) =
            subsetTriSum ({x_star} : Finset H) (triSlot sl_i) a1 b1 := by
        intro a1 b1 hb1
        have hts : (triSlot sl_i x_star) = sl_i := if_pos rfl
        have h := subsetTriSum_insert (Finset.notMem_empty x_star) (triSlot sl_i)
          (deg := 0) (by omega) polyDeg_unit
          (fun a2 b2 _ => (subsetTriSum_empty (triSlot sl_i) a2 b2).symm) (a := a1) hb1
        simpa [hts] using h
      have h1_deg : PolyDeg ({x_star} : Finset H).card
          (mulTri [(0, 1)] sl_i.1 sl_i.2.1 sl_i.2.2) := by
        rw [Finset.card_singleton]
        exact polyDeg_mulTri (by omega) polyDeg_unit sl_i.1 sl_i.2.1 sl_i.2.2
      obtain ⟨_, hevC⟩ := subsetTriSum_union_const (triSlot sl_i) cTri Cset {x_star}
        (Finset.disjoint_singleton_left.mpr hC_not)
        (by rw [Finset.card_singleton, hC_card]; omega)
        (fun x hx => by dsimp only [triSlot]; exact if_neg (fun e : x = x_star => hC_not (e ▸ hx)))
        h1_deg h1_ev
      rw [← hC_card, hevC ea eb heb16]
      have hun : ({x_star} : Finset H) ∪ Cset = insert x_star Cset := Finset.singleton_union ..
      rw [hun]
    rw [show rRaw = 1 from rfl]
    rw [evalPolyAB_combineRolePoly, if_neg (by decide), hb1, hb2, hb3, hb4,
      hslot_ev sl.1, hslot_ev sl.2.1, hslot_ev sl.2.2.1, hslot_ev sl.2.2.2, hP_eq]
    dsimp only [roleRates]
    unfold subsetTriSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hcond
    · rw [Finset.prod_insert hC_not, Finset.prod_insert hC_not,
        Finset.prod_insert hC_not, Finset.prod_insert hC_not, Finset.prod_insert hC_not]
      have hC_same : ∀ sl_i,
          (∏ x ∈ Cset, triAt (triSlot sl_i x) (y x)) =
            ∏ x ∈ Cset, triAt (triActual x) (y x) :=
        fun sl_i => Finset.prod_congr rfl fun x hx => by
          dsimp only [triSlot, triActual]
          rw [if_neg (fun e : x = x_star => hC_not (e ▸ hx)), if_pos (mem_filter_iff.mp hx).2]
      rw [hC_same sl.1, hC_same sl.2.1, hC_same sl.2.2.1, hC_same sl.2.2.2]
      have hts_star : ∀ sl_i, triSlot sl_i x_star = sl_i := fun _ => if_pos rfl
      rw [hts_star, hts_star, hts_star, hts_star]
      have hact_star : triActual x_star =
          (2 * sl.1.1 + 1 * sl.2.1.1 + 1 * sl.2.2.1.1 + 1 * sl.2.2.2.1,
           2 * sl.1.2.1 + 1 * sl.2.1.2.1 + 1 * sl.2.2.1.2.1 + 1 * sl.2.2.2.2.1,
           2 * sl.1.2.2 + 1 * sl.2.1.2.2 + 1 * sl.2.2.1.2.2 + 1 * sl.2.2.2.2.2) := by
        dsimp only [triActual]
        rw [hs_star, if_neg (by decide)]
        try rfl
      rw [hact_star]
      cases y x_star <;> simp [triAt] <;> ring
    · simp
  · -- Case `outR = 2`: marked fresh (`L = {x★}`, `1 ≤ m`, `4 ≤ sh`)
    have hm_ge1 : 1 ≤ m := by dsimp only [m]; omega
    have hsh4 : 4 ≤ sh := by
      by_contra hlt4
      have : (2 : ℕ) = 0 := by
        rw [if_pos (Or.inl (Nat.lt_of_not_le hlt4))] at hrole
        exact hrole
      omega
    have hum : useMarked = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hsh4, decide_eq_true hm_ge1⟩
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hbs_marked hum
    obtain ⟨x_star, hx_star⟩ := Finset.card_eq_one.mp hL1
    have hs_star : s x_star = .fresh :=
      (mem_filter_iff.mp (hL (hx_star ▸ Finset.mem_singleton_self x_star))).2
    let E0 := A ∪ W
    have hE0_card : E0.card = m - 1 := by
      dsimp only [E0, m]
      rw [Finset.card_union_of_disjoint (hdisj_pool hA hW (by decide)), hL1]
      omega
    have hx_not_E0 : x_star ∉ E0 := fun he => by
      rcases Finset.mem_union.mp he with ha | hw
      · have := (mem_filter_iff.mp (hA ha)).2; rw [hs_star] at this; cases this
      · have := (mem_filter_iff.mp (hW hw)).2; rw [hs_star] at this; cases this
    have hx_not_C : x_star ∉ Cset := fun hc => by
      have := (mem_filter_iff.mp hc).2; rw [hs_star] at this; cases this
    have hdisj_E0C : Disjoint E0 Cset :=
      Finset.disjoint_union_left.mpr
        ⟨hdisj_pool hA (Finset.Subset.refl _) (by decide),
         hdisj_pool hW (Finset.Subset.refl _) (by decide)⟩
    have hP_eq : P = insert x_star (E0 ∪ Cset) := by
      dsimp only [P, E0, Cset]; unfold Reentry.ChainBins.Group.roster
      rw [hx_star]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    let triSlot (sl_i : ℤ × ℤ × ℤ) (x : H) : ℤ × ℤ × ℤ :=
      if x = x_star then sl_i else if s x = .center then cTri else fTri
    have hslot_ev : ∀ (sl_i : ℤ × ℤ × ℤ),
        evalPolyAB (powTri k' cTri.1 cTri.2.1 cTri.2.2
          (mulTri (powTri (m - 1) fTri.1 fTri.2.1 fTri.2.2 [(0, 1)])
            sl_i.1 sl_i.2.1 sl_i.2.2)) (16 * ea + eb) =
        subsetTriSum (insert x_star (E0 ∪ Cset)) (triSlot sl_i) ea eb := by
      intro sl_i
      obtain ⟨hdegE0, hevE0⟩ := subsetTriSum_union_const (triSlot sl_i) fTri E0 ∅ (p₀ := [(0, 1)])
        (Finset.disjoint_empty_left E0) (by rw [Finset.card_empty, hE0_card]; omega)
        (fun x hx => by
          dsimp only [triSlot]
          rw [if_neg (fun e : x = x_star => hx_not_E0 (e ▸ hx))]
          rcases Finset.mem_union.mp hx with ha | hw
          · rw [(mem_filter_iff.mp (hA ha)).2, if_neg (by decide)]
          · rw [(mem_filter_iff.mp (hW hw)).2, if_neg (by decide)])
        (by simpa using polyDeg_unit)
        (fun a1 b1 _ => (subsetTriSum_empty (triSlot sl_i) a1 b1).symm)
      rw [Finset.empty_union] at hevE0
      simp only [Finset.card_empty, zero_add] at hdegE0
      rw [← hE0_card]
      have hts_x : triSlot sl_i x_star = sl_i := if_pos rfl
      have h1_ev : ∀ a1 b1, b1 < 16 →
          evalPolyAB (mulTri (powTri E0.card fTri.1 fTri.2.1 fTri.2.2 [(0, 1)])
            sl_i.1 sl_i.2.1 sl_i.2.2) (16 * a1 + b1) =
          subsetTriSum (insert x_star E0) (triSlot sl_i) a1 b1 := by
        intro a1 b1 hb16'
        have h := subsetTriSum_insert hx_not_E0 (triSlot sl_i)
          (deg := E0.card) (by rw [hE0_card]; omega) hdegE0 hevE0 (a := a1) hb16'
        rwa [hts_x] at h
      have hcard_ins : (insert x_star E0).card = E0.card + 1 :=
        Finset.card_insert_of_notMem hx_not_E0
      have h1_deg : PolyDeg (insert x_star E0).card
          (mulTri (powTri E0.card fTri.1 fTri.2.1 fTri.2.2 [(0, 1)])
            sl_i.1 sl_i.2.1 sl_i.2.2) := by
        rw [hcard_ins]
        exact polyDeg_mulTri (by rw [hE0_card]; omega) hdegE0 sl_i.1 sl_i.2.1 sl_i.2.2
      obtain ⟨_, hevC⟩ := subsetTriSum_union_const (triSlot sl_i) cTri Cset (insert x_star E0)
        (Finset.disjoint_insert_left.mpr ⟨hx_not_C, hdisj_E0C⟩)
        (by rw [hcard_ins, hE0_card, hC_card]; omega)
        (fun x hx => by
          dsimp only [triSlot]
          rw [if_neg (fun e : x = x_star => hx_not_C (e ▸ hx)), if_pos (mem_filter_iff.mp hx).2])
        h1_deg h1_ev
      rw [← hC_card, hevC ea eb heb16]
      have hun : insert x_star E0 ∪ Cset = insert x_star (E0 ∪ Cset) :=
        Finset.insert_union x_star E0 Cset
      rw [hun]
    rw [show rRaw = 2 + d.val from rfl]
    rw [evalPolyAB_combineRolePoly, if_neg (by omega : ¬ (2 + d.val = 0)),
      hb1, hb2, hb3, hb4,
      hslot_ev sl.1, hslot_ev sl.2.1, hslot_ev sl.2.2.1, hslot_ev sl.2.2.2, hP_eq]
    have hx_not_EC : x_star ∉ E0 ∪ Cset := by
      simp [Finset.mem_union, hx_not_E0, hx_not_C]
    unfold subsetTriSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hcond
    · rw [Finset.prod_insert hx_not_EC, Finset.prod_insert hx_not_EC,
        Finset.prod_insert hx_not_EC, Finset.prod_insert hx_not_EC, Finset.prod_insert hx_not_EC]
      have hEC_same : ∀ sl_i,
          (∏ x ∈ E0 ∪ Cset, triAt (triSlot sl_i x) (y x)) =
            ∏ x ∈ E0 ∪ Cset, triAt (triActual x) (y x) := by
        intro sl_i
        refine Finset.prod_congr rfl fun x hx => ?_
        dsimp only [triSlot, triActual]
        rw [if_neg (fun e : x = x_star => hx_not_EC (e ▸ hx))]
        rcases Finset.mem_union.mp hx with hxE0 | hxC
        · rcases Finset.mem_union.mp hxE0 with ha | hw
          · rw [(mem_filter_iff.mp (hA ha)).2, if_neg (by decide), if_neg (by decide), hfTri_eq]
            try rfl
          · rw [(mem_filter_iff.mp (hW hw)).2, if_neg (by decide), if_neg (by decide), hfTri_eq]
            try rfl
        · rw [if_pos (mem_filter_iff.mp hxC).2, if_pos (mem_filter_iff.mp hxC).2]
      rw [hEC_same sl.1, hEC_same sl.2.1, hEC_same sl.2.2.1, hEC_same sl.2.2.2]
      have hts_star : ∀ sl_i, triSlot sl_i x_star = sl_i := fun _ => if_pos rfl
      rw [hts_star, hts_star, hts_star, hts_star]
      have hroles_d : roleRates (2 + d.val) =
          (Reentry.Paired.ChainHistory.spike d.val 0,
           Reentry.Paired.ChainHistory.spike d.val 1,
           Reentry.Paired.ChainHistory.spike d.val 2,
           Reentry.Paired.ChainHistory.spike d.val 3) := by
        fin_cases d <;> decide
      rw [hroles_d]
      have hact_star : triActual x_star =
          ((Reentry.Paired.ChainHistory.spike d.val 0 : ℤ) * sl.1.1 +
           (Reentry.Paired.ChainHistory.spike d.val 1 : ℤ) * sl.2.1.1 +
           (Reentry.Paired.ChainHistory.spike d.val 2 : ℤ) * sl.2.2.1.1 +
           (Reentry.Paired.ChainHistory.spike d.val 3 : ℤ) * sl.2.2.2.1,
           (Reentry.Paired.ChainHistory.spike d.val 0 : ℤ) * sl.1.2.1 +
           (Reentry.Paired.ChainHistory.spike d.val 1 : ℤ) * sl.2.1.2.1 +
           (Reentry.Paired.ChainHistory.spike d.val 2 : ℤ) * sl.2.2.1.2.1 +
           (Reentry.Paired.ChainHistory.spike d.val 3 : ℤ) * sl.2.2.2.2.1,
           (Reentry.Paired.ChainHistory.spike d.val 0 : ℤ) * sl.1.2.2 +
           (Reentry.Paired.ChainHistory.spike d.val 1 : ℤ) * sl.2.1.2.2 +
           (Reentry.Paired.ChainHistory.spike d.val 2 : ℤ) * sl.2.2.1.2.2 +
           (Reentry.Paired.ChainHistory.spike d.val 3 : ℤ) * sl.2.2.2.2.2) := by
        dsimp only [triActual]
        rw [hs_star, if_neg (by decide)]
        try rfl
      rw [hact_star]
      cases y x_star <;> simp [triAt] <;> ring
    · simp

theorem box_sum_eq_picks_Z {H : Type} [Fintype H] [DecidableEq H]
    (u b : ℕ) (s : H → Reentry.Paired.ChainHistory.Kind) (P : Finset H)
    (sw sh_bool : Bool) (d : Fin 4) (S : Finset ℕ) (zVal : ℤ) (ea eb jb : ℕ) :
    let N := Paths.radix b
    (∑ t ∈ _root_.Alias29.Transform.box (Uniform2754.ChainMask.top (Paths.cap b)),
      Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
        (fun f => Short2755.Primary.RootGame.Alias29.bin N f jb) t *
      (∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
        if Reentry.Paired.ChainHistory.population y .two = ea ∧
           Reentry.Paired.ChainHistory.population y .one = eb then
          ∏ x : ↥P,
            ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
              (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run) t : ℤ) *
              entryChargeZ S zVal (s x.val)
                (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                (y x) (Uniform2754.ChainActive.move opt)
        else 0)) =
    ∑ p : Reentry.ChainBins.Group.Pick u b s P,
      if Uniform2754.ChainActive.counts p .two = ea ∧
         Uniform2754.ChainActive.counts p .one = eb then
        (∏ e ∈ S, if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℤ) else 1) *
          (Uniform2754.ChainActive.mass p sw sh_bool d : ℤ) *
          (zVal ^ wideCount (Uniform2754.ChainActive.runs p)) *
          (∑ z : ↥P → Fin N,
            (Short2755.Primary.RootGame.Alias29.bin N
              (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℤ))
      else 0 := by
  intro N
  apply Int.cast_injective (α := ℚ)
  have hcharge_eq : ∀ (x : ↥P) (yx : Reentry.Paired.ChainHistory.Kind)
      (r : Reentry.Paired.Choice),
      (entryChargeZ S zVal (s x.val)
        (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j) yx r : ℚ) =
      Uniform2754.ChainActive.charge sw sh_bool d S (s x.val) yx r *
        (if r.run.wide then (zVal : ℚ) else 1) := by
    intro x yx r
    unfold entryChargeZ Uniform2754.ChainActive.charge Uniform2754.ChainActive.unitCost
      Reentry.ChainBins.skip
    by_cases hout : Reentry.Paired.ChainHistory.output r = yx
    · rw [if_pos hout, if_pos hout]
      generalize (Reentry.Run.atom 1 r.shape).copies / 2 = q
      push_cast
      by_cases hc : s x.val = .center <;> simp [hc] <;> ring
    · rw [if_neg hout, if_neg hout]; simp
  have hprod_pick : ∀ (p : Reentry.ChainBins.Group.Pick u b s P)
      (y : ↥P → Reentry.Paired.ChainHistory.Kind),
      (∏ x : ↥P,
        Uniform2754.ChainActive.charge sw sh_bool d S (s x.val) (y x)
          (Reentry.ChainBins.Group.emit p x) *
          (if (Reentry.ChainBins.Group.emit p x).run.wide then (zVal : ℚ) else 1)) =
      if Uniform2754.ChainActive.out p = y then
        (∏ e ∈ S, if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℚ) else 1) *
          (Uniform2754.ChainActive.mass p sw sh_bool d : ℚ) *
          ((zVal : ℚ) ^ wideCount (Uniform2754.ChainActive.runs p))
      else 0 := by
    intro p y
    rw [Finset.prod_mul_distrib, Uniform2754.ChainActive.chargeEq]
    by_cases hy : Uniform2754.ChainActive.out p = y
    · rw [if_pos hy, if_pos hy]
      have hwide :
          (∏ x : ↥P, if (Reentry.ChainBins.Group.emit p x).run.wide then (zVal : ℚ) else 1) =
            (zVal : ℚ) ^ wideCount (Uniform2754.ChainActive.runs p) := by
        unfold wideCount Uniform2754.ChainActive.runs
        exact (Finset.prod_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl).trans
          (prod_filter_eq_prod_ite.symm.trans (Finset.prod_const (zVal : ℚ)))
      rw [hwide]
      try rfl
    · rw [if_neg hy, if_neg hy, zero_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  have hper_y : ∀ y : ↥P → Reentry.Paired.ChainHistory.Kind,
      (∑ t ∈ _root_.Alias29.Transform.box (Uniform2754.ChainMask.top (Paths.cap b)),
        (Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
          (fun f => Short2755.Primary.RootGame.Alias29.bin N f jb) t : ℚ) *
        (if Reentry.Paired.ChainHistory.population y .two = ea ∧
            Reentry.Paired.ChainHistory.population y .one = eb then
          ∏ x : ↥P,
            ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
              (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run) t : ℚ) *
              (entryChargeZ S zVal (s x.val)
                (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                (y x) (Uniform2754.ChainActive.move opt) : ℚ)
        else 0)) =
      if Reentry.Paired.ChainHistory.population y .two = ea ∧
         Reentry.Paired.ChainHistory.population y .one = eb then
        ∑ p : Reentry.ChainBins.Group.Pick u b s P,
          if Uniform2754.ChainActive.out p = y then
            (∏ e ∈ S, if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℚ) else 1) *
              (Uniform2754.ChainActive.mass p sw sh_bool d : ℚ) *
              ((zVal : ℚ) ^ wideCount (Uniform2754.ChainActive.runs p)) *
              (∑ z : ↥P → Fin N,
                (Short2755.Primary.RootGame.Alias29.bin N
                  (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℚ))
          else 0
      else 0 := by
    intro y
    by_cases hab : Reentry.Paired.ChainHistory.population y .two = ea ∧
        Reentry.Paired.ChainHistory.population y .one = eb
    · simp only [if_pos hab]
      simp_rw [hcharge_eq]
      have hg := Uniform2754.ChainMask.grouped (Paths.cap b) (Paths.vec b) (H := ↥P)
        (A := fun x => Uniform2754.ChainActive.Options u b (s x.val))
        (fun z i => Paths.bounded b z _)
        (fun _ opt => Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
        (fun x opt =>
          Uniform2754.ChainActive.charge sw sh_bool d S (s x.val) (y x)
            (Uniform2754.ChainActive.move opt) *
          (if (Uniform2754.ChainActive.move opt).run.wide then (zVal : ℚ) else 1))
        (fun f => Short2755.Primary.RootGame.Alias29.bin N f jb)
      refine hg.symm.trans (Finset.sum_congr rfl fun p _ => ?_)
      change (∑ z : ↥P → Fin N,
          (Short2755.Primary.RootGame.Alias29.bin N
            (Uniform2754.ChainMask.covered (Paths.cap b) (Paths.vec b)
              (fun x => Uniform2754.ChainActive.channel (Uniform2754.ChainActive.runs p x)) z) jb : ℚ)) *
        (∏ x : ↥P,
          Uniform2754.ChainActive.charge sw sh_bool d S (s x.val) (y x)
            (Reentry.ChainBins.Group.emit p x) *
          (if (Reentry.ChainBins.Group.emit p x).run.wide then (zVal : ℚ) else 1)) = _
      rw [hprod_pick p y]
      simp_rw [Uniform2754.ChainActive.sameRank]
      split_ifs
      · ring
      · ring
    · simp [hab]
  rw [Finset.sum_congr rfl fun y _ => hper_y y]
  simp_rw [Uniform2754.ChainActive.distribute]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (Uniform2754.ChainActive.out p)]
  · change (if Reentry.Paired.ChainHistory.population (Uniform2754.ChainActive.out p) .two = ea ∧
        Reentry.Paired.ChainHistory.population (Uniform2754.ChainActive.out p) .one = eb then
        if Uniform2754.ChainActive.out p = Uniform2754.ChainActive.out p then _ else 0
      else 0) = _
    rw [if_pos rfl]
    simp only [show ∀ k, Reentry.Paired.ChainHistory.population (Uniform2754.ChainActive.out p) k =
      Uniform2754.ChainActive.counts p k from fun k => rfl]
    by_cases hc : Uniform2754.ChainActive.counts p .two = ea ∧
        Uniform2754.ChainActive.counts p .one = eb
    · rw [if_pos hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (if_pos hc).symm
    · rw [if_neg hc, Finset.sum_congr rfl fun j _ => if_neg hc, Finset.sum_const_zero]
  · intro y _ hne
    simp [Ne.symm hne]
  · intro hna
    exact (hna (Finset.mem_univ _)).elim

end Uniform2754.ChainDetailed.Product.RankCert
