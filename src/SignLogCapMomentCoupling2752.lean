import SignLogCapMomentOwnerCouple2752
import SignLogCapDescendant2752
import SignLogHeapRuleTip2752

/-! The joint stage split and corrected rank counts for CERT.3.2.6.C.
See StageCouplingSplit2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node)
open Uniform2752.SignSheet15 (stageCap stageLimit)
open Uniform2752.Trees (Shape ht0 ht1 ht2)
open Uniform2754.Calls (Width Half Quarter Band shape Fair Tape Expanded)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
open Classical

theorem shortage_miss_intersection {Tree Offers : Type} [Fintype Tree] [Fintype Offers]
    (short : Tree → Prop) (miss : Offers → Prop) (badCap : ℝ)
    (hshort : (𝔼 t : Tree, if short t then (1 : ℝ) else 0) ≤ 1 / 8192)
    (hmiss : (𝔼 o : Offers, if miss o then (1 : ℝ) else 0) ≤ badCap) :
    (𝔼 p : Tree × Offers, if short p.1 ∧ miss p.2 then (1 : ℝ) else 0) ≤ badCap / 8192 := by
  have product :
      (𝔼 p : Tree × Offers, if short p.1 ∧ miss p.2 then (1 : ℝ) else 0) =
        (𝔼 t : Tree, if short t then (1 : ℝ) else 0) *
          (𝔼 o : Offers, if miss o then (1 : ℝ) else 0) := by
    rw [ex_prod, expect_mul]
    refine expect_congr rfl fun t _ => ?_
    rw [mul_expect]
    refine expect_congr rfl fun o _ => ?_
    by_cases ht : short t <;> by_cases ho : miss o <;> simp [ht, ho]
  rw [product]
  have missNonneg : 0 ≤ 𝔼 o : Offers, if miss o then (1 : ℝ) else 0 :=
    expect_nonneg fun o _ => by split <;> norm_num
  calc
    _ ≤ (1 / 8192 : ℝ) * badCap := mul_le_mul hshort hmiss missNonneg (by norm_num)
    _ = badCap / 8192 := by ring

/-- One slot separates old ranks from the added ranks at that site. -/
def rankArrays (V : Type) {old new : ℕ} (le : old ≤ new) :
    (Fin new → V) ≃ (Fin old → V) × (Fin (new - old) → V) :=
  let index : Fin old ⊕ Fin (new - old) ≃ Fin new :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le le))
  (Equiv.arrowCongr index.symm (Equiv.refl V)).trans
    (Equiv.sumArrowEquivProdArrow (Fin old) (Fin (new - old)) V)

theorem rankArrays_old {V : Type} {old new : ℕ} (le : old ≤ new)
    (words : Fin new → V) (i : Fin old) :
    (rankArrays V le words).1 i = words (Fin.castLE le i) := by
  apply congrArg words
  apply Fin.ext
  rfl

theorem expect_old_ranks {V : Type} [Fintype V] [Nonempty V] {old new : ℕ}
    (le : old ≤ new) (f : (Fin old → V) → ℝ) :
    (𝔼 words : Fin new → V, f (rankArrays V le words).1) =
      𝔼 words : Fin old → V, f words := by
  calc
    _ = 𝔼 p : (Fin old → V) × (Fin (new - old) → V), f p.1 :=
      ex_equiv (rankArrays V le) (fun p => f p.1)
    _ = _ := ex_fst f

def ownerTreeSlots : Shp → ℕ
  | .tip _ => 0
  | .join _ _ l r => (ownerTreeSlots l + l.cap) + (ownerTreeSlots r + r.cap)

theorem owner_tree_slots_card : ∀ s : Shp, Fintype.card (ShpSite s) = ownerTreeSlots s
  | .tip _ => by
    change Fintype.card Empty = 0
    simp
  | .join _ _ l r => by
    change Fintype.card ((ShpSite l ⊕ Fin l.cap) ⊕ (ShpSite r ⊕ Fin r.cap)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, owner_tree_slots_card l,
      owner_tree_slots_card r, ownerTreeSlots]

theorem tree_site_card : ∀ sh : Shape, Fintype.card (TreeSite sh) = resCoords sh
  | .leaf _ => by
    change Fintype.card Empty = 0
    simp
  | .join _ n _ l r => by
    change Fintype.card ((Fin n ⊕ Fin n) ⊕ TreeSite l ⊕ TreeSite r) = _
    simp only [Fintype.card_sum, Fintype.card_fin, tree_site_card l, tree_site_card r, resCoords]
    omega

/-- The first hashes at double tips, with one index per leaf output. -/
def LeafScratchSite : Shape → Type
  | .leaf w => Fin w
  | .join _ _ _ l r => LeafScratchSite l ⊕ LeafScratchSite r

instance instFintypeLeafScratchSite : ∀ sh : Shape, Fintype (LeafScratchSite sh)
  | .leaf w => inferInstanceAs (Fintype (Fin w))
  | .join _ _ _ l r => by
    haveI := instFintypeLeafScratchSite l
    haveI := instFintypeLeafScratchSite r
    exact inferInstanceAs (Fintype (LeafScratchSite l ⊕ LeafScratchSite r))

def leafScratchSlots : Shape → ℕ
  | .leaf w => w
  | .join _ _ _ l r => leafScratchSlots l + leafScratchSlots r

theorem leaf_scratch_site_card : ∀ sh : Shape, Fintype.card (LeafScratchSite sh) = leafScratchSlots sh
  | .leaf w => by
    change Fintype.card (Fin w) = w
    exact Fintype.card_fin w
  | .join _ _ _ l r => by
    change Fintype.card (LeafScratchSite l ⊕ LeafScratchSite r) = _
    simp only [Fintype.card_sum, leaf_scratch_site_card l, leaf_scratch_site_card r, leafScratchSlots]

abbrev ExpandedOwnerSite (w : Width) := OwnerSite w ⊕ Half w ⊕ Quarter w

theorem owner_old_slot_count (w : Width) :
    Fintype.card (ExpandedOwnerSite w) = match w with
      | .w16 => 779071 | .w32 => 785439 | .w64 => 804415 := by
  simp only [ExpandedOwnerSite, OwnerSite, Half, Quarter, Band, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, owner_tree_slots_card]
  cases w <;> decide +kernel

theorem ht0_old_slot_count : Fintype.card (TreeSite ht0) + ht0.out = 993926 := by
  rw [tree_site_card] <;> decide +kernel

theorem ht1_old_slot_count :
    Fintype.card (TreeSite ht1) + Fintype.card (LeafScratchSite ht1) + ht1.out = 1194537 := by
  rw [tree_site_card, leaf_scratch_site_card] <;> decide +kernel

theorem ht2_old_slot_count :
    Fintype.card (TreeSite ht2) + Fintype.card (LeafScratchSite ht2) + ht2.out = 1433359 := by
  rw [tree_site_card, leaf_scratch_site_card] <;> decide +kernel

theorem owner_installed_slot_count (w : Width) :
    Fintype.card (ExpandedOwnerSite w) +
      (2 * (stageCap 0 - 9667) + 4 * (2640 - 2319) + 8 * (1250 - 1183)) +
      (stageLimit 0 - (shape w).cap) = match w with
      | .w16 => 1213876 | .w32 => 1220244 | .w64 => 1239220 := by
  rw [owner_old_slot_count]
  cases w <;> decide +kernel

theorem ht0_installed_slot_count :
    (Fintype.card (TreeSite ht0) + ht0.out) +
      (2 * (stageCap 1 - 10611) + 4 * (2540 - 2430)) +
      (stageLimit 1 - ht0.out) = 1198224 := by
  rw [ht0_old_slot_count] <;> decide +kernel

theorem later_installed_offer_limits :
    stageLimit 2 = ht1.out ∧ stageLimit 3 = ht2.out := by
  decide +kernel

private def sumRanks {A B C D : Type} (left : A ↪ C) (right : B ↪ D) :
    A ⊕ B ↪ C ⊕ D where
  toFun := Sum.map left right
  inj' := by
    intro a b eq
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (left.injective (Sum.inl.inj eq))
      | inr y => cases eq
    | inr x =>
      cases b with
      | inl y => cases eq
      | inr y => exact congrArg Sum.inr (right.injective (Sum.inr.inj eq))

def growOwnerTree (minimum : ℕ → ℕ) : ℕ → Shp → Shp
  | depth, .tip n => .tip (max n (minimum depth))
  | depth, .join b n l r => .join b (max n (minimum depth))
      (growOwnerTree minimum (depth + 1) l) (growOwnerTree minimum (depth + 1) r)

private theorem growOwnerTree_cap (minimum : ℕ → ℕ) (depth : ℕ) (s : Shp) :
    (growOwnerTree minimum depth s).cap = max s.cap (minimum depth) := by
  cases s <;> rfl

def growOwnerSites (minimum : ℕ → ℕ) :
    (depth : ℕ) → (s : Shp) → ShpSite s ↪ ShpSite (growOwnerTree minimum depth s)
  | _, .tip _ => Function.Embedding.refl Empty
  | depth, .join _ _ l r =>
    sumRanks (sumRanks (growOwnerSites minimum (depth + 1) l)
      (Fin.castLEEmb (by rw [growOwnerTree_cap]; exact le_max_left _ _)))
      (sumRanks (growOwnerSites minimum (depth + 1) r)
        (Fin.castLEEmb (by rw [growOwnerTree_cap]; exact le_max_left _ _)))

def growStageTree (minimum : ℕ → ℕ) : ℕ → Shape → Shape
  | depth, .leaf n => .leaf (max n (minimum depth))
  | depth, .join m n t l r => .join m (max n (minimum (depth + 1))) (max t (minimum depth))
      (growStageTree minimum (depth + 1) l) (growStageTree minimum (depth + 1) r)

private theorem growStageTree_out (minimum : ℕ → ℕ) (depth : ℕ) (sh : Shape) :
    (growStageTree minimum depth sh).out = max sh.out (minimum depth) := by
  cases sh <;> rfl

def growTreeSites (minimum : ℕ → ℕ) :
    (depth : ℕ) → (sh : Shape) → TreeSite sh ↪ TreeSite (growStageTree minimum depth sh)
  | _, .leaf _ => Function.Embedding.refl Empty
  | depth, .join _ n _ l r =>
    let edge : Fin n ↪ Fin (max n (minimum (depth + 1))) := Fin.castLEEmb (le_max_left _ _)
    sumRanks (sumRanks edge edge)
      (sumRanks (growTreeSites minimum (depth + 1) l) (growTreeSites minimum (depth + 1) r))

private def restrictChildTape {R : Type} {old wide : ℕ} (fits : old ≤ wide)
    (tape : Uniform2752.Salt.Tape wide R) : Uniform2752.Salt.Tape old R :=
  tape ∘ sumRanks (Fin.castLEEmb fits) (Fin.castLEEmb fits)

private theorem restrict_child_tape_rows {R : Type} [Nonempty R] {old wide : ℕ}
    (fits : old ≤ wide) (tape : Uniform2752.Salt.Tape wide R) :
    Uniform2752.Salt.left (restrictChildTape fits tape) = (Uniform2752.Salt.left tape).take old ∧
    Uniform2752.Salt.right (restrictChildTape fits tape) = (Uniform2752.Salt.right tape).take old := by
  constructor
  · apply List.ext_getElem (by simp [Uniform2752.Salt.left, List.length_take, Nat.min_eq_left fits])
    intro i hi _
    have small : i < old := by simpa [Uniform2752.Salt.left] using hi
    unfold Uniform2752.Salt.left
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, Uniform2752.Salt.row,
      dif_pos small, dif_pos (small.trans_le fits)] <;> rfl
  · apply List.ext_getElem (by simp [Uniform2752.Salt.right, List.length_take, Nat.min_eq_left fits])
    intro i hi _
    have small : i < old := by simpa [Uniform2752.Salt.right] using hi
    unfold Uniform2752.Salt.right
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, Uniform2752.Salt.row,
      dif_pos small, dif_pos (small.trans_le fits)] <;> rfl

/-- Retain the old prefix of each residue tape, preserving its side and node. -/
def restrictStageResidues (minimum : ℕ → ℕ) :
    (depth : ℕ) → (sh : Shape) → ResTree (growStageTree minimum depth sh) → ResTree sh
  | _, .leaf _, _ => ()
  | depth, .join _ n _ l r, tape =>
    (restrictChildTape (le_max_left n (minimum (depth + 1))) tape.1,
      restrictStageResidues minimum (depth + 1) l tape.2.1,
      restrictStageResidues minimum (depth + 1) r tape.2.2)

/-- Every reached node can satisfy the old demand inside its original rank square. -/
def OldDemand : (sh : Shape) → ResTree sh → ℕ → Prop
  | .leaf width, _, demand => demand ≤ width
  | .join m n out l r, tape, demand =>
    letI : Nonempty (Fin (max 1 m)) :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m)⟩⟩
    let stopped := Uniform2752.Salt.reach tape.1 demand
    demand ≤ out ∧
      demand ≤ (disc Uniform2752.Salt.same (Uniform2752.Salt.left tape.1)
        (Uniform2752.Salt.right tape.1) (2 * n)).length ∧
      OldDemand l tape.2.1 ((stopped + 1) / 2) ∧ OldDemand r tape.2.2 (stopped / 2)

/-- The enlarged and priced ideal trees charge the same cost on a successful old demand. -/
theorem WShape_grow_eq_of_old_demand (wt : ℕ) (minimum : ℕ → ℕ) :
    ∀ (sh : Shape) (depth : ℕ) (tape : ResTree (growStageTree minimum depth sh)) (demand : ℕ),
      OldDemand sh (restrictStageResidues minimum depth sh tape) demand →
      WShape wt (growStageTree minimum depth sh) tape demand =
        WShape wt sh (restrictStageResidues minimum depth sh tape) demand
  | .leaf _, _, _, _, _ => rfl
  | .join m n out l r, depth, tape, demand, valid => by
    letI : Nonempty (Fin (max 1 m)) :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m)⟩⟩
    let fits : n ≤ max n (minimum (depth + 1)) := le_max_left _ _
    let old := restrictChildTape fits tape.1
    let oldLeft := restrictStageResidues minimum (depth + 1) l tape.2.1
    let oldRight := restrictStageResidues minimum (depth + 1) r tape.2.2
    let stopped := Uniform2752.Salt.reach old demand
    change demand ≤ out ∧
      demand ≤ (disc Uniform2752.Salt.same (Uniform2752.Salt.left old)
        (Uniform2752.Salt.right old) (2 * n)).length ∧
      OldDemand l oldLeft ((stopped + 1) / 2) ∧ OldDemand r oldRight (stopped / 2) at valid
    obtain ⟨left, right⟩ := restrict_child_tape_rows fits tape.1
    have enough := valid.2.1
    change demand ≤ (disc Uniform2752.Salt.same
      (Uniform2752.Salt.left (restrictChildTape fits tape.1))
      (Uniform2752.Salt.right (restrictChildTape fits tape.1)) (2 * n)).length at enough
    rw [left, right, Uniform2752.GiveUp.LogRows.Orders.disc_take_old_square _ _ _ le_rfl] at enough
    have stoppedEq : stopped = Uniform2752.Salt.reach tape.1 demand := by
      change Uniform2752.Salt.reach (restrictChildTape fits tape.1) demand = _
      unfold Uniform2752.Salt.reach
      rw [left, right]
      exact Uniform2752.GiveUp.LogRows.Orders.tauH_take_old_square _ _ _
        (by simpa [Uniform2752.Salt.left] using fits)
        (by simpa [Uniform2752.Salt.right] using fits) enough
    have leftCost := WShape_grow_eq_of_old_demand wt minimum l (depth + 1) tape.2.1
      ((stopped + 1) / 2) valid.2.2.1
    have rightCost := WShape_grow_eq_of_old_demand wt minimum r (depth + 1) tape.2.2
      (stopped / 2) valid.2.2.2
    change Uniform2752.Salt.reach tape.1 demand +
        WShape wt (growStageTree minimum (depth + 1) l) tape.2.1
          ((Uniform2752.Salt.reach tape.1 demand + 1) / 2) +
        WShape wt (growStageTree minimum (depth + 1) r) tape.2.2
          (Uniform2752.Salt.reach tape.1 demand / 2) =
      stopped + WShape wt l oldLeft ((stopped + 1) / 2) + WShape wt r oldRight (stopped / 2)
    rw [← stoppedEq, leftCost, rightCost]

/-- Grouping and reducing the old words gives the restricted widened residue tree. -/
theorem stage_residues_project (minimum : ℕ → ℕ) :
    ∀ (depth : ℕ) (sh : Shape) (words : TreeSite (growStageTree minimum depth sh) → BitVec 256),
      restrictStageResidues minimum depth sh
          (resTreeOf (growStageTree minimum depth sh)
            (ansTreeEquiv (growStageTree minimum depth sh) words)) =
        resTreeOf sh (ansTreeEquiv sh (words ∘ growTreeSites minimum depth sh))
  | _, .leaf _, _ => rfl
  | depth, .join _ _ _ l r, words => by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact stage_residues_project minimum (depth + 1) l
          (fun i => words (Sum.inr (Sum.inl i)))
      · exact stage_residues_project minimum (depth + 1) r
          (fun i => words (Sum.inr (Sum.inr i)))

/-- Assemble the residue tape of an old square from its left and right word slots. -/
def rankResidueTape {n total m : ℕ} (positive : 0 < m)
    (left right : Fin n ↪ Fin total) (words : Fin total → Ans) :
    Uniform2752.Salt.Tape n (Fin m) :=
  Sum.elim (fun k => resMod m positive (words (left k)))
    (fun k => resMod m positive (words (right k)))

/-- An old rank square's discovery length equals the fixed-site match count. -/
theorem disc_rank_residues_eq_cntS {n total m : ℕ} (positive : 0 < m)
    (left right : Fin n ↪ Fin total) (words : Fin total → Ans) :
    letI : Nonempty (Fin m) := ⟨⟨0, positive⟩⟩
    let tape := rankResidueTape positive left right words
    (disc Uniform2752.Salt.same (Uniform2752.Salt.left tape)
      (Uniform2752.Salt.right tape) (2 * n)).length =
      cntS (Uniform2752.CapRowBounds.label120 m) (univ.map left) (univ.map right) words := by
  letI : Nonempty (Fin m) := ⟨⟨0, positive⟩⟩
  let tape := rankResidueTape positive left right words
  change (disc Uniform2752.Salt.same (Uniform2752.Salt.left tape)
    (Uniform2752.Salt.right tape) (2 * n)).length = _
  have test (a b : Ans) :
      Uniform2752.Salt.same (resMod m positive a) (resMod m positive b) =
        decide (Uniform2752.CapRowBounds.label120 m a = Uniform2752.CapRowBounds.label120 m b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Uniform2752.Salt.same, decide_eq_true_eq]
    exact ⟨fun eq => congrArg Fin.val eq, Fin.ext⟩
  refine Uniform2752.GiveUp.LogRows.Orders.disc_length_eq_cntS
    Uniform2752.Salt.same (Uniform2752.CapRowBounds.label120 m) (resMod m positive)
    (resMod m positive) test left right words (Uniform2752.Salt.left tape)
    (Uniform2752.Salt.right tape) (by simp [Uniform2752.Salt.left])
    (by simp [Uniform2752.Salt.right]) ?_ ?_
  · intro k hk
    simp [Uniform2752.Salt.left, Uniform2752.Salt.row, tape, rankResidueTape, hk]
  · intro k hk
    simp [Uniform2752.Salt.right, Uniform2752.Salt.row, tape, rankResidueTape, hk]

/-- The full modulus-one square supplies every output cap at most its area. -/
theorem full_old_square_mod_one {n cap : ℕ} (tape : Uniform2752.Salt.Tape n (Fin 1))
    (fits : cap ≤ n * n) :
    cap ≤ (disc Uniform2752.Salt.same (Uniform2752.Salt.left tape)
      (Uniform2752.Salt.right tape) (2 * n)).length := by
  let xs := Uniform2752.Salt.left tape
  let ys := Uniform2752.Salt.right tape
  have hx : xs.length = n := by simp [xs, Uniform2752.Salt.left]
  have hy : ys.length = n := by simp [ys, Uniform2752.Salt.right]
  have test : Uniform2752.Salt.same (R := Fin 1) = fun _ _ => true := by
    funext a b
    simp [Uniform2752.Salt.same, Subsingleton.elim a b]
  have stop : Uniform2752.GiveUp.LogRows.Orders.stopStep xs ys = 2 * n := by
    unfold Uniform2752.GiveUp.LogRows.Orders.stopStep
    rw [hx, hy, Nat.min_eq_left (by omega)]
  have full := Uniform2752.GiveUp.LogRows.Orders.disc_mod_one_full xs ys hx hy fits
  rw [stop] at full
  change cap ≤ (disc Uniform2752.Salt.same xs ys (2 * n)).length
  rw [test, ← full]
  exact List.length_take_le' _ _

/-- Every old join square supplies its full old output cap. -/
def FullOldSquares : (sh : Shape) → ResTree sh → Prop
  | .leaf _, _ => True
  | .join m n cap l r, tape =>
    letI : Nonempty (Fin (max 1 m)) :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m)⟩⟩
    cap ≤ (disc Uniform2752.Salt.same (Uniform2752.Salt.left tape.1)
      (Uniform2752.Salt.right tape.1) (2 * n)).length ∧
      FullOldSquares l tape.2.1 ∧ FullOldSquares r tape.2.2

theorem oldDemand_of_full_old_squares :
    ∀ (sh : Shape) (tape : ResTree sh) (demand : ℕ), sh.valid = true →
      FullOldSquares sh tape → demand ≤ sh.out → OldDemand sh tape demand
  | .leaf _, _, _, _, _, fits => fits
  | .join m n cap l r, tape, demand, valid, full, fits => by
    letI : Nonempty (Fin (max 1 m)) :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m)⟩⟩
    have bounds : l.out = n ∧ r.out = n ∧ l.valid = true ∧ r.valid = true := by
      simp only [Shape.valid, Bool.and_eq_true, beq_iff_eq] at valid
      tauto
    obtain ⟨leftCap, rightCap, leftValid, rightValid⟩ := bounds
    change demand ≤ cap at fits
    change cap ≤ (disc Uniform2752.Salt.same (Uniform2752.Salt.left tape.1)
      (Uniform2752.Salt.right tape.1) (2 * n)).length ∧
      FullOldSquares l tape.2.1 ∧ FullOldSquares r tape.2.2 at full
    let stopped := Uniform2752.Salt.reach tape.1 demand
    have stop_le : stopped ≤ 2 * n := by
      have bound := Uniform2754.Calls.stop_bound Uniform2752.Salt.same
        (Uniform2752.Salt.left tape.1) (Uniform2752.Salt.right tape.1) demand
      simp only [Uniform2752.Salt.left, Uniform2752.Salt.right, List.length_map,
        List.length_range] at bound
      have bound' : stopped ≤ n + n := bound
      omega
    change demand ≤ cap ∧
      demand ≤ (disc Uniform2752.Salt.same (Uniform2752.Salt.left tape.1)
        (Uniform2752.Salt.right tape.1) (2 * n)).length ∧
      OldDemand l tape.2.1 ((stopped + 1) / 2) ∧ OldDemand r tape.2.2 (stopped / 2)
    exact ⟨fits, fits.trans full.1,
      oldDemand_of_full_old_squares l tape.2.1 ((stopped + 1) / 2) leftValid full.2.1
        (by omega),
      oldDemand_of_full_old_squares r tape.2.2 (stopped / 2) rightValid full.2.2
        (by omega)⟩

private def ownerMinimum : ℕ → ℕ
  | 0 => stageLimit 0
  | 1 => stageCap 0
  | 2 => 2640
  | 3 => 1250
  | _ => 0

private def ht0Minimum : ℕ → ℕ
  | 0 => stageLimit 1
  | 1 => stageCap 1
  | 2 => 2540
  | _ => 0

def installedOwnerTree (w : Width) : Shp := growOwnerTree ownerMinimum 0 (shape w)

def installedHT0Tree : Shape := growStageTree ht0Minimum 0 ht0

section HeapShape
open Signer.Scan.Attached (Layer)
open LowerFrames (count choose)
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor rem_val)

/-- The shape whose node dimensions are installed in the lower heap. -/
def lowerStageShape : Layer → Shape
  | .ht0 => installedHT0Tree
  | .ht1 => ht1
  | .ht2 => ht2

/-- Enumerate frame number, join modulus and output cap; the root has no stored output list. -/
def shapeHeapRows : ℕ → Shape → List (ℕ × ℕ × ℕ)
  | j, .leaf width => [(j, 0, width)]
  | j, .join m _ cap l r =>
    (j, m, if j = 1 then 0 else cap) ::
      (shapeHeapRows (2 * j) l ++ shapeHeapRows (2 * j + 1) r)

/-- The installed rows in physical frame order. -/
def installedHeapRows (l : Layer) : List (ℕ × ℕ × ℕ) :=
  (List.range' 1 (count l - 1)).map fun j => (j, LogHeap.modulus l j, LogHeap.capacity l j)

theorem installed_stage_shape_rows (l : Layer) :
    (shapeHeapRows 1 (lowerStageShape l)).mergeSort (fun a b => decide (a.1 ≤ b.1)) =
      installedHeapRows l := by
  cases l <;> decide +kernel

theorem installed_stage_shape_rows_perm (l : Layer) :
    (shapeHeapRows 1 (lowerStageShape l)).Perm (installedHeapRows l) := by
  rw [← installed_stage_shape_rows l]
  exact (List.mergeSort_perm _ _).symm

/-- A join's two incoming tape widths agree with its children's output caps. -/
def stageChildWidths : Shape → Bool
  | .leaf _ => true
  | .join _ width _ l r =>
    (l.out == width) && (r.out == width) && stageChildWidths l && stageChildWidths r

theorem installed_stage_child_widths (l : Layer) : stageChildWidths (lowerStageShape l) = true := by
  cases l <;> decide +kernel

/-- The installed-style frame and rank of an output word in a shape. -/
def treeSiteFrameRank : (frame : ℕ) → (sh : Shape) → TreeSite sh → ℕ × ℕ
  | _, .leaf _, site => site.elim
  | frame, .join _ _ _ _ _, .inl (.inl k) => (2 * frame, k.val)
  | frame, .join _ _ _ _ _, .inl (.inr k) => (2 * frame + 1, k.val)
  | frame, .join _ _ _ l _, .inr (.inl site) => treeSiteFrameRank (2 * frame) l site
  | frame, .join _ _ _ _ r, .inr (.inr site) => treeSiteFrameRank (2 * frame + 1) r site

private theorem shape_heap_rows_frame_ge :
    ∀ (sh : Shape) (frame : ℕ) (row : ℕ × ℕ × ℕ), row ∈ shapeHeapRows frame sh → frame ≤ row.1
  | .leaf width, frame, row, present => by
    have eq : row = (frame, 0, width) := List.mem_singleton.mp present
    rw [eq] <;> exact le_rfl
  | .join m _ cap l r, frame, row, present => by
    change row ∈ (frame, m, if frame = 1 then 0 else cap) ::
      (shapeHeapRows (2 * frame) l ++ shapeHeapRows (2 * frame + 1) r) at present
    rcases List.mem_cons.mp present with eq | below
    · rw [eq] <;> exact le_rfl
    · rcases List.mem_append.mp below with left | right
      · exact (show frame ≤ 2 * frame by omega).trans
          (shape_heap_rows_frame_ge l (2 * frame) row left)
      · exact (show frame ≤ 2 * frame + 1 by omega).trans
          (shape_heap_rows_frame_ge r (2 * frame + 1) row right)

private theorem shape_heap_row_at_root (sh : Shape) {frame : ℕ} (nonroot : 1 < frame) :
    ∃ m, (frame, m, sh.out) ∈ shapeHeapRows frame sh := by
  cases sh with
  | leaf width => exact ⟨0, by simp [shapeHeapRows, Shape.out]⟩
  | join m n cap l r =>
    exact ⟨m, by simp [shapeHeapRows, Shape.out, show frame ≠ 1 by omega]⟩

private theorem shape_heap_root_row_cap (sh : Shape) {frame m cap : ℕ} (nonroot : 1 < frame)
    (present : (frame, m, cap) ∈ shapeHeapRows frame sh) : cap = sh.out := by
  cases sh with
  | leaf width =>
    have eq : (frame, m, cap) = (frame, 0, width) := List.mem_singleton.mp present
    exact congrArg (fun row : ℕ × ℕ × ℕ => row.2.2) eq
  | join modulus n out l r =>
    change (frame, m, cap) ∈ (frame, modulus, if frame = 1 then 0 else out) ::
      (shapeHeapRows (2 * frame) l ++ shapeHeapRows (2 * frame + 1) r) at present
    rcases List.mem_cons.mp present with eq | below
    · simpa [Shape.out, show frame ≠ 1 by omega] using
        congrArg (fun row : ℕ × ℕ × ℕ => row.2.2) eq
    · rcases List.mem_append.mp below with left | right
      · have bound := shape_heap_rows_frame_ge l (2 * frame) (frame, m, cap) left
        change 2 * frame ≤ frame at bound
        omega
      · have bound := shape_heap_rows_frame_ge r (2 * frame + 1) (frame, m, cap) right
        change 2 * frame + 1 ≤ frame at bound
        omega

private theorem child_widths_of_join {m n cap : ℕ} {l r : Shape}
    (valid : stageChildWidths (.join m n cap l r) = true) :
    l.out = n ∧ r.out = n ∧ stageChildWidths l = true ∧ stageChildWidths r = true := by
  simpa only [stageChildWidths, Bool.and_eq_true, beq_iff_eq, and_assoc] using valid

theorem treeSiteFrameRank_row :
    ∀ (sh : Shape) (frame : ℕ) (site : TreeSite sh), 1 ≤ frame →
      stageChildWidths sh = true →
      let pair := treeSiteFrameRank frame sh site
      frame < pair.1 ∧ ∃ m cap, (pair.1, m, cap) ∈ shapeHeapRows frame sh ∧ pair.2 < cap
  | .leaf _, _, site, _, _ => site.elim
  | .join m n cap l r, frame, site, positive, valid => by
    obtain ⟨leftWidth, rightWidth, leftValid, rightValid⟩ := child_widths_of_join valid
    rcases site with (k | k) | below | below
    · obtain ⟨tag, row⟩ := shape_heap_row_at_root l (show 1 < 2 * frame by omega)
      exact ⟨show frame < 2 * frame by omega, tag, l.out,
        List.mem_cons_of_mem _ (List.mem_append_left _ row),
        by simpa only [leftWidth] using k.isLt⟩
    · obtain ⟨tag, row⟩ := shape_heap_row_at_root r (show 1 < 2 * frame + 1 by omega)
      exact ⟨show frame < 2 * frame + 1 by omega, tag, r.out,
        List.mem_cons_of_mem _ (List.mem_append_right _ row),
        by simpa only [rightWidth] using k.isLt⟩
    · obtain ⟨strict, tag, width, row, fits⟩ :=
        treeSiteFrameRank_row l (2 * frame) below (by omega) leftValid
      exact ⟨(show frame ≤ 2 * frame by omega).trans_lt strict, tag, width,
        List.mem_cons_of_mem _ (List.mem_append_left _ row), fits⟩
    · obtain ⟨strict, tag, width, row, fits⟩ :=
        treeSiteFrameRank_row r (2 * frame + 1) below (by omega) rightValid
      exact ⟨(show frame ≤ 2 * frame + 1 by omega).trans_lt strict, tag, width,
        List.mem_cons_of_mem _ (List.mem_append_right _ row), fits⟩

theorem treeSiteFrameRank_exists (sh : Shape) (frame : ℕ) (positive : 1 ≤ frame)
    (valid : stageChildWidths sh = true) {j m cap k : ℕ} (below : frame < j)
    (row : (j, m, cap) ∈ shapeHeapRows frame sh) (fits : k < cap) :
    ∃ site, treeSiteFrameRank frame sh site = (j, k) := by
  induction sh generalizing frame with
  | leaf width =>
    have eq : (j, m, cap) = (frame, 0, width) := List.mem_singleton.mp row
    exact absurd (congrArg Prod.fst eq) (ne_of_gt below)
  | join tag width out l r ihL ihR =>
    obtain ⟨leftWidth, rightWidth, leftValid, rightValid⟩ := child_widths_of_join valid
    change (j, m, cap) ∈ (frame, tag, if frame = 1 then 0 else out) ::
      (shapeHeapRows (2 * frame) l ++ shapeHeapRows (2 * frame + 1) r) at row
    rcases List.mem_cons.mp row with eq | descendants
    · exact absurd (congrArg Prod.fst eq) (ne_of_gt below)
    rcases List.mem_append.mp descendants with left | right
    · by_cases atChild : j = 2 * frame
      · subst j
        have own := shape_heap_root_row_cap l (by omega : 1 < 2 * frame) left
        exact ⟨Sum.inl (Sum.inl ⟨k, by simpa only [own, leftWidth] using fits⟩), rfl⟩
      · have ge := shape_heap_rows_frame_ge l (2 * frame) (j, m, cap) left
        change 2 * frame ≤ j at ge
        obtain ⟨site, eq⟩ : ∃ site, treeSiteFrameRank (2 * frame) l site = (j, k) := by
          apply ihL (2 * frame) (by omega) leftValid (by omega) left <;> assumption
        exact ⟨Sum.inr (Sum.inl site), eq⟩
    · by_cases atChild : j = 2 * frame + 1
      · subst j
        have own := shape_heap_root_row_cap r (by omega : 1 < 2 * frame + 1) right
        exact ⟨Sum.inl (Sum.inr ⟨k, by simpa only [own, rightWidth] using fits⟩), rfl⟩
      · have ge := shape_heap_rows_frame_ge r (2 * frame + 1) (j, m, cap) right
        change 2 * frame + 1 ≤ j at ge
        obtain ⟨site, eq⟩ : ∃ site, treeSiteFrameRank (2 * frame + 1) r site = (j, k) := by
          apply ihR (2 * frame + 1) (by omega) rightValid (by omega) right <;> assumption
        exact ⟨Sum.inr (Sum.inr site), eq⟩

/-- Every installed nonroot output frame rank is represented by a price-tree site. -/
theorem installed_treeSiteFrameRank_exists (l : Layer) {j k : ℕ}
    (nonroot : 2 ≤ j) (frame : j < count l) (rank : k < LogHeap.capacity l j) :
    ∃ site, treeSiteFrameRank 1 (lowerStageShape l) site = (j, k) := by
  have member : j ∈ List.range' 1 (count l - 1) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have row : (j, LogHeap.modulus l j, LogHeap.capacity l j) ∈ installedHeapRows l :=
    List.mem_map.mpr ⟨j, member, rfl⟩
  exact treeSiteFrameRank_exists (lowerStageShape l) 1 le_rfl (installed_stage_child_widths l)
    (by omega) ((installed_stage_shape_rows_perm l).mem_iff.mpr row) rank

private def separateTreeSides (A B C D : Type) : ((A ⊕ B) ⊕ C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl c) => .inl (.inr c)
    | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inr (.inl b) => .inl (.inr b)
    | .inl (.inr c) => .inr (.inl c)
    | .inr (.inr d) => .inr (.inr d)
  left_inv := by intro x; rcases x with (a | b) | c | d <;> rfl
  right_inv := by intro x; rcases x with (a | c) | b | d <;> rfl

private theorem child_rank_injective {A : Type} {width frame : ℕ} {f : A → ℕ × ℕ}
    (inj : Function.Injective f) (below : ∀ a, frame < (f a).1) :
    Function.Injective (Sum.elim (fun k : Fin width => (frame, k.val)) f) := by
  rintro (k | a) (j | b) eq
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.snd eq))
  · exact False.elim ((ne_of_lt (below b)) (congrArg Prod.fst eq))
  · exact False.elim ((ne_of_lt (below a)) (congrArg Prod.fst eq).symm)
  · exact congrArg Sum.inr (inj eq)

private theorem shape_child_frames_nodup {m n cap frame : ℕ} {l r : Shape}
    (distinct : ((shapeHeapRows frame (.join m n cap l r)).map Prod.fst).Nodup) :
    (((shapeHeapRows (2 * frame) l).map Prod.fst) ++
      ((shapeHeapRows (2 * frame + 1) r).map Prod.fst)).Nodup := by
  have tail := (List.nodup_cons.mp (show (frame ::
    ((shapeHeapRows (2 * frame) l ++ shapeHeapRows (2 * frame + 1) r).map Prod.fst)).Nodup
      from distinct)).2
  simpa only [List.map_append] using tail

theorem treeSiteFrameRank_injective :
    ∀ (sh : Shape) (frame : ℕ), 1 ≤ frame → stageChildWidths sh = true →
      ((shapeHeapRows frame sh).map Prod.fst).Nodup →
      Function.Injective (treeSiteFrameRank frame sh)
  | .leaf _, _, _, _, _ => fun site _ _ => site.elim
  | .join m n cap l r, frame, positive, valid, distinct => by
    obtain ⟨_, _, leftValid, rightValid⟩ := child_widths_of_join valid
    obtain ⟨leftDistinct, rightDistinct, separate⟩ :=
      List.nodup_append.mp (shape_child_frames_nodup distinct)
    let leftRank := Sum.elim (fun k : Fin n => (2 * frame, k.val)) (treeSiteFrameRank (2 * frame) l)
    let rightRank := Sum.elim (fun k : Fin n => (2 * frame + 1, k.val))
      (treeSiteFrameRank (2 * frame + 1) r)
    have leftInj : Function.Injective leftRank :=
      child_rank_injective (treeSiteFrameRank_injective l (2 * frame) (by omega) leftValid leftDistinct)
        (fun site => (treeSiteFrameRank_row l (2 * frame) site (by omega) leftValid).1)
    have rightInj : Function.Injective rightRank :=
      child_rank_injective
        (treeSiteFrameRank_injective r (2 * frame + 1) (by omega) rightValid rightDistinct)
        (fun site => (treeSiteFrameRank_row r (2 * frame + 1) site (by omega) rightValid).1)
    have leftMem (slot : Fin n ⊕ TreeSite l) :
        (leftRank slot).1 ∈ (shapeHeapRows (2 * frame) l).map Prod.fst := by
      cases slot with
      | inl k =>
        obtain ⟨t, row⟩ := shape_heap_row_at_root l (by omega : 1 < 2 * frame)
        exact List.mem_map.mpr ⟨(2 * frame, t, l.out), row, rfl⟩
      | inr site =>
        obtain ⟨_, t, width, row, _⟩ := treeSiteFrameRank_row l (2 * frame) site (by omega) leftValid
        exact List.mem_map.mpr ⟨_, row, rfl⟩
    have rightMem (slot : Fin n ⊕ TreeSite r) :
        (rightRank slot).1 ∈ (shapeHeapRows (2 * frame + 1) r).map Prod.fst := by
      cases slot with
      | inl k =>
        obtain ⟨t, row⟩ := shape_heap_row_at_root r (by omega : 1 < 2 * frame + 1)
        exact List.mem_map.mpr ⟨(2 * frame + 1, t, r.out), row, rfl⟩
      | inr site =>
        obtain ⟨_, t, width, row, _⟩ :=
          treeSiteFrameRank_row r (2 * frame + 1) site (by omega) rightValid
        exact List.mem_map.mpr ⟨_, row, rfl⟩
    let sides := separateTreeSides (Fin n) (Fin n) (TreeSite l) (TreeSite r)
    have regroup : treeSiteFrameRank frame (.join m n cap l r) =
        Sum.elim leftRank rightRank ∘ sides := by
      funext site
      rcases site with (a | b) | a | b <;> rfl
    rw [regroup]
    exact (leftInj.sumElim rightInj (fun a b eq =>
      separate _ (leftMem a) _ (rightMem b) (congrArg Prod.fst eq))).comp sides.injective

private theorem frame_range_nodup (frame n : ℕ) : (List.range' frame n).Nodup := by
  induction n generalizing frame with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.nodup_cons]
    exact ⟨fun bad => by have bounds := List.mem_range'_1.mp bad; omega, ih _⟩

private theorem installed_shape_frames_nodup (l : Layer) :
    ((shapeHeapRows 1 (lowerStageShape l)).map Prod.fst).Nodup := by
  apply ((installed_stage_shape_rows_perm l).map Prod.fst).nodup_iff.mpr
  simpa [installedHeapRows, List.map_map, Function.comp_def] using frame_range_nodup 1 (count l - 1)

/-- The price sites embed into the installed output frame/rank pairs. -/
theorem installed_treeSiteFrameRank_injective (l : Layer) :
    Function.Injective (treeSiteFrameRank 1 (lowerStageShape l)) :=
  treeSiteFrameRank_injective _ _ le_rfl (installed_stage_child_widths l)
    (installed_shape_frames_nodup l)

/-- The installed output index, with scratch and offer slots kept separate. -/
abbrev InstalledOutputRank (l : Layer) :=
  {p : ℕ × ℕ // 2 ≤ p.1 ∧ p.1 < count l ∧ p.2 < LogHeap.capacity l p.1}

private theorem installed_treeSiteFrameRank_bounds (l : Layer) (site : TreeSite (lowerStageShape l)) :
    let p := treeSiteFrameRank 1 (lowerStageShape l) site
    2 ≤ p.1 ∧ p.1 < count l ∧ p.2 < LogHeap.capacity l p.1 := by
  intro p
  obtain ⟨below, m, cap, row, rank⟩ :=
    treeSiteFrameRank_row (lowerStageShape l) 1 site le_rfl (installed_stage_child_widths l)
  have installed := (installed_stage_shape_rows_perm l).mem_iff.mp row
  obtain ⟨j, frame, eq⟩ := List.mem_map.mp installed
  have id : j = p.1 := congrArg Prod.fst eq
  have capacity : LogHeap.capacity l j = cap := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) eq
  have bounds := List.mem_range'_1.mp frame
  exact ⟨by omega, by omega, by simpa only [← id, capacity] using rank⟩

/-- The price-tree sites are exactly the installed nonroot output ranks. -/
noncomputable def installedTreeSiteEquiv (l : Layer) : TreeSite (lowerStageShape l) ≃ InstalledOutputRank l :=
  Equiv.ofBijective (fun site => ⟨treeSiteFrameRank 1 (lowerStageShape l) site,
    installed_treeSiteFrameRank_bounds l site⟩)
    ⟨fun _ _ eq => installed_treeSiteFrameRank_injective l (congrArg Subtype.val eq),
      fun rank => by
        obtain ⟨site, eq⟩ := installed_treeSiteFrameRank_exists l rank.property.1
          rank.property.2.1 rank.property.2.2
        exact ⟨site, Subtype.ext eq⟩⟩

#print axioms installed_treeSiteFrameRank_injective
#print axioms installedTreeSiteEquiv
#print axioms treeSiteFrameRank_row
#print axioms installed_treeSiteFrameRank_exists

/-- The installed-style frame and rank of an independent scratch word at a leaf. -/
def leafScratchFrameRank : (frame : ℕ) → (sh : Shape) → LeafScratchSite sh → ℕ × ℕ
  | frame, .leaf _, k => (frame, k.val)
  | frame, .join _ _ _ l _, .inl site => leafScratchFrameRank (2 * frame) l site
  | frame, .join _ _ _ _ r, .inr site => leafScratchFrameRank (2 * frame + 1) r site

private theorem leafScratchFrameRank_row :
    ∀ (sh : Shape) (frame : ℕ) (site : LeafScratchSite sh),
      let pair := leafScratchFrameRank frame sh site
      ∃ cap, (pair.1, 0, cap) ∈ shapeHeapRows frame sh ∧ pair.2 < cap
  | .leaf cap, _, k => ⟨cap, List.mem_cons_self .., k.isLt⟩
  | .join _ _ _ l _, frame, .inl site => by
    obtain ⟨cap, row, fits⟩ := leafScratchFrameRank_row l (2 * frame) site
    exact ⟨cap, List.mem_cons_of_mem _ (List.mem_append_left _ row), fits⟩
  | .join _ _ _ _ r, frame, .inr site => by
    obtain ⟨cap, row, fits⟩ := leafScratchFrameRank_row r (2 * frame + 1) site
    exact ⟨cap, List.mem_cons_of_mem _ (List.mem_append_right _ row), fits⟩

private def positiveJoinModuli : Shape → Bool
  | .leaf _ => true
  | .join m _ _ l r => decide (0 < m) && positiveJoinModuli l && positiveJoinModuli r

private theorem installed_positive_join_moduli (l : Layer) : positiveJoinModuli (lowerStageShape l) = true := by
  cases l <;> decide +kernel

private theorem leafScratchFrameRank_exists {j k cap : ℕ} (sh : Shape) (frame : ℕ)
    (valid : positiveJoinModuli sh = true)
    (row : (j, 0, cap) ∈ shapeHeapRows frame sh) (fits : k < cap) :
    ∃ site, leafScratchFrameRank frame sh site = (j, k) := by
  induction sh generalizing frame with
  | leaf width =>
    have eq : (j, 0, cap) = (frame, 0, width) := List.mem_singleton.mp row
    have id : j = frame := congrArg Prod.fst eq
    have widthEq : cap = width := congrArg (fun r : ℕ × ℕ × ℕ => r.2.2) eq
    exact ⟨⟨k, widthEq ▸ fits⟩, Prod.ext id.symm rfl⟩
  | join m n width l r ihL ihR =>
    have good : 0 < m ∧ positiveJoinModuli l = true ∧ positiveJoinModuli r = true := by
      simpa only [positiveJoinModuli, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using valid
    change (j, 0, cap) ∈ (frame, m, if frame = 1 then 0 else width) ::
      (shapeHeapRows (2 * frame) l ++ shapeHeapRows (2 * frame + 1) r) at row
    rcases List.mem_cons.mp row with same | below
    · exact absurd (congrArg (fun row : ℕ × ℕ × ℕ => row.2.1) same).symm (ne_of_gt good.1)
    rcases List.mem_append.mp below with left | right
    · obtain ⟨site, eq⟩ : ∃ site, leafScratchFrameRank (2 * frame) l site = (j, k) := by
        apply ihL (2 * frame) good.2.1 left <;> assumption
      exact ⟨Sum.inl site, eq⟩
    · obtain ⟨site, eq⟩ : ∃ site, leafScratchFrameRank (2 * frame + 1) r site = (j, k) := by
        apply ihR (2 * frame + 1) good.2.2 right <;> assumption
      exact ⟨Sum.inr site, eq⟩

private theorem leafScratchFrameRank_injective :
    ∀ (sh : Shape) (frame : ℕ), ((shapeHeapRows frame sh).map Prod.fst).Nodup →
      Function.Injective (leafScratchFrameRank frame sh)
  | .leaf width, _, _ => fun _ _ eq => Fin.ext (congrArg Prod.snd eq)
  | .join m n cap l r, frame, distinct => by
    obtain ⟨leftDistinct, rightDistinct, separate⟩ :=
      List.nodup_append.mp (shape_child_frames_nodup distinct)
    change Function.Injective (Sum.elim (leafScratchFrameRank (2 * frame) l)
      (leafScratchFrameRank (2 * frame + 1) r))
    refine (leafScratchFrameRank_injective l (2 * frame) leftDistinct).sumElim
      (leafScratchFrameRank_injective r (2 * frame + 1) rightDistinct) ?_
    intro left right eq
    obtain ⟨_, lrow, _⟩ := leafScratchFrameRank_row l (2 * frame) left
    obtain ⟨_, rrow, _⟩ := leafScratchFrameRank_row r (2 * frame + 1) right
    exact separate _ (List.mem_map.mpr ⟨_, lrow, rfl⟩) _
      (List.mem_map.mpr ⟨_, rrow, rfl⟩) (congrArg Prod.fst eq)

/-- Physical scratch slots are the installed rank intervals at the tip frames. -/
abbrev InstalledScratchRank (l : Layer) :=
  {p : ℕ × ℕ // count l / 2 ≤ p.1 ∧ p.1 < count l ∧ p.2 < LogHeap.capacity l p.1}

private theorem installed_leaf_mod_zero (l : Layer) {j : ℕ} (leaf : count l / 2 ≤ j) :
    LogHeap.modulus l j = 0 := by
  cases l <;> simp only [count, choose] at leaf <;>
    simp (disch := omega) only [LogHeap.modulus, LogHeap.schedule, if_pos, if_neg]

private theorem installed_leafScratchFrameRank_bounds (l : Layer) (site : LeafScratchSite (lowerStageShape l)) :
    let p := leafScratchFrameRank 1 (lowerStageShape l) site
    count l / 2 ≤ p.1 ∧ p.1 < count l ∧ p.2 < LogHeap.capacity l p.1 := by
  intro p
  obtain ⟨cap, row, rank⟩ := leafScratchFrameRank_row (lowerStageShape l) 1 site
  have installed := (installed_stage_shape_rows_perm l).mem_iff.mp row
  obtain ⟨j, frame, eq⟩ := List.mem_map.mp installed
  have id : j = p.1 := congrArg Prod.fst eq
  have tag : LogHeap.modulus l j = 0 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) eq
  have capacity : LogHeap.capacity l j = cap := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) eq
  have bounds := List.mem_range'_1.mp frame
  have leaf := (LogHeap.tip_test l j).mp (by rw [tag] <;> rfl)
  exact ⟨by omega, by omega, by simpa only [← id, capacity] using rank⟩

private theorem installed_leafScratchFrameRank_exists (l : Layer) {j k : ℕ}
    (leaf : count l / 2 ≤ j) (frame : j < count l) (rank : k < LogHeap.capacity l j) :
    ∃ site, leafScratchFrameRank 1 (lowerStageShape l) site = (j, k) := by
  have nonzero : 1 ≤ j := by
    have large := LogHeap.Logical.count_big l
    omega
  have member : j ∈ List.range' 1 (count l - 1) := List.mem_range'_1.mpr ⟨nonzero, by omega⟩
  have row : (j, 0, LogHeap.capacity l j) ∈ installedHeapRows l :=
    List.mem_map.mpr ⟨j, member, by rw [installed_leaf_mod_zero l leaf]⟩
  exact leafScratchFrameRank_exists (lowerStageShape l) 1 (installed_positive_join_moduli l)
    ((installed_stage_shape_rows_perm l).mem_iff.mpr row) rank

/-- The scratch factor used by double tips is indexed exactly by installed tip frame ranks. -/
noncomputable def installedLeafScratchEquiv (l : Layer) :
    LeafScratchSite (lowerStageShape l) ≃ InstalledScratchRank l :=
  Equiv.ofBijective (fun site => ⟨leafScratchFrameRank 1 (lowerStageShape l) site,
    installed_leafScratchFrameRank_bounds l site⟩)
    ⟨fun _ _ eq => leafScratchFrameRank_injective _ _ (installed_shape_frames_nodup l)
        (congrArg Subtype.val eq),
      fun rank => by
        obtain ⟨site, eq⟩ := installed_leafScratchFrameRank_exists l rank.property.1
          rank.property.2.1 rank.property.2.2
        exact ⟨site, Subtype.ext eq⟩⟩

#print axioms installedLeafScratchEquiv

theorem installed_tip_parent_mod_one (l : Layer) {j : ℕ}
    (leaf : count l / 2 ≤ j) (bound : j < count l) : LogHeap.modulus l (j / 2) = 1 := by
  cases l <;> simp only [count, choose] at leaf bound <;>
    simp (disch := omega) only [LogHeap.modulus, LogHeap.schedule, if_pos, if_neg]

/-- Both kinds of installed tip land under a modulus-one join and have tag zero. -/
theorem installed_tip_tag_zero (l : Layer) (H : LogHeap.Logical.Heap) (v : BitVec 256)
    (leaf : count l / 2 ≤ H.active) (bound : H.active < count l) :
    LogHeap.Logical.tipLabel l H v = 0 := by
  have modOne (a : Word) : rv64_remu a (divisor 1) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [rem_val (show Fits 1 by unfold Fits; decide)]
    simp
  unfold LogHeap.Logical.tipLabel
  rw [installed_tip_parent_mod_one l leaf bound]
  unfold TopHash.residue
  rw [modOne] <;> rfl

#print axioms installed_stage_shape_rows
#print axioms installed_stage_child_widths
#print axioms installed_tip_parent_mod_one
#print axioms installed_tip_tag_zero
end HeapShape

abbrev InstalledOwnerRanks (w : Width) :=
  (ShpSite (installedOwnerTree w) ⊕ Fin (installedOwnerTree w).cap) ⊕ Half w ⊕ Quarter w

abbrev InstalledHT0Ranks :=
  TreeSite installedHT0Tree ⊕ Fin installedHT0Tree.out

def ownerRankEmbedding (w : Width) : ExpandedOwnerSite w ↪ InstalledOwnerRanks w :=
  sumRanks (sumRanks (growOwnerSites ownerMinimum 0 (shape w))
    (Fin.castLEEmb (by unfold installedOwnerTree; rw [growOwnerTree_cap]; exact le_max_left _ _)))
    (Function.Embedding.refl _)

def ht0RankEmbedding : (TreeSite ht0 ⊕ Fin ht0.out) ↪ InstalledHT0Ranks :=
  sumRanks (growTreeSites ht0Minimum 0 ht0)
    (Fin.castLEEmb (by unfold installedHT0Tree; rw [growStageTree_out]; exact le_max_left _ _))

theorem owner_old_projection_fair {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (w : Width) :
    Fair (fun words : InstalledOwnerRanks w → V => words ∘ ownerRankEmbedding w) :=
  Fair.restrict (ownerRankEmbedding w)

theorem ht0_old_projection_fair {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] :
    Fair (fun words : InstalledHT0Ranks → V => words ∘ ht0RankEmbedding) :=
  Fair.restrict ht0RankEmbedding

theorem installed_owner_ranks_card (w : Width) :
    Fintype.card (InstalledOwnerRanks w) = match w with
      | .w16 => 1213876 | .w32 => 1220244 | .w64 => 1239220 := by
  simp only [InstalledOwnerRanks, Half, Quarter, Band, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, owner_tree_slots_card]
  cases w <;> decide +kernel

theorem installed_ht0_ranks_card : Fintype.card InstalledHT0Ranks = 1198224 := by
  simp only [InstalledHT0Ranks, Fintype.card_sum, Fintype.card_fin, tree_site_card] <;> decide +kernel

private def arrangeExpandedOwner (w : Width) :
    ((ExpandedOwnerSite w → Ans) × Tape Node Ans w) ≃
      (((OwnerSite w → Ans) × Tape Node Ans w) × ((Half w → Ans) × (Quarter w → Ans))) :=
  let Index := (OwnerSite w → Ans)
  let Bands := (Half w → Ans) × (Quarter w → Ans)
  let Spares := Tape Node Ans w
  let split : (ExpandedOwnerSite w → Ans) ≃ Index × Bands :=
    (Equiv.sumArrowEquivProdArrow (OwnerSite w) (Half w ⊕ Quarter w) Ans).trans
      (Equiv.prodCongr (Equiv.refl Index) (Equiv.sumArrowEquivProdArrow (Half w) (Quarter w) Ans))
  let rearrange : (Index × Bands) × Spares ≃ (Index × Spares) × Bands :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (Equiv.prodCongr split (Equiv.refl Spares)).trans rearrange

def installedOwnerPriceTape (w : Width) :
    ((InstalledOwnerRanks w → Ans) × Tape Node Ans w) → Expanded Node Ans w :=
  Prod.map (embedOwnerTape w) id ∘ arrangeExpandedOwner w ∘
    Prod.map (fun words => words ∘ ownerRankEmbedding w) id

theorem installed_owner_price_tape_fair (w : Width) : Fair (installedOwnerPriceTape w) := by
  let Bands := (Half w → Ans) × (Quarter w → Ans)
  have old := (owner_old_projection_fair (V := Ans) w).prod
    (Fair.equiv (Equiv.refl (Tape Node Ans w)))
  have embedded := (fair_embedOwnerTape w).prod (Fair.equiv (Equiv.refl Bands))
  exact (old.comp (Fair.equiv (arrangeExpandedOwner w))).comp embedded

def treeOfferEquiv (sh : Shape) (offers : ℕ) :
    ((TreeSite sh ⊕ Fin offers) → BitVec 256) ≃ (AnsTree sh × (Fin offers → BitVec 256)) :=
  (Equiv.sumArrowEquivProdArrow (TreeSite sh) (Fin offers) (BitVec 256)).trans
    (Equiv.prodCongr (ansTreeEquiv sh) (Equiv.refl _))

theorem ht0_price_arrays_fair :
    Fair (fun words : InstalledHT0Ranks → BitVec 256 =>
      treeOfferEquiv ht0 ht0.out (words ∘ ht0RankEmbedding)) :=
  ht0_old_projection_fair.comp (Fair.equiv (treeOfferEquiv ht0 ht0.out))

/-- A full old-square count on the price array identifies the installed HT0 ideal cost. -/
theorem ht0_ideal_cost_eq_of_full_old_squares (wt demand : ℕ)
    (words : InstalledHT0Ranks → BitVec 256)
    (fits : demand ≤ ht0.out)
    (full : FullOldSquares ht0
      (resTreeOf ht0 (treeOfferEquiv ht0 ht0.out (words ∘ ht0RankEmbedding)).1)) :
    WShape wt installedHT0Tree
        (resTreeOf installedHT0Tree (treeOfferEquiv installedHT0Tree installedHT0Tree.out words).1)
        demand =
      WShape wt ht0 (resTreeOf ht0 (treeOfferEquiv ht0 ht0.out (words ∘ ht0RankEmbedding)).1)
        demand := by
  have projection :
      restrictStageResidues ht0Minimum 0 ht0
          (resTreeOf installedHT0Tree
            (treeOfferEquiv installedHT0Tree installedHT0Tree.out words).1) =
        resTreeOf ht0 (treeOfferEquiv ht0 ht0.out (words ∘ ht0RankEmbedding)).1 :=
    stage_residues_project ht0Minimum 0 ht0 (words ∘ Sum.inl)
  rw [← projection]
  apply WShape_grow_eq_of_old_demand
  apply oldDemand_of_full_old_squares
  · exact Uniform2752.Trees.valid_ht 0
  · rw [projection]
    exact full
  · exact fits

instance instDecidableEqLeafScratchSite : ∀ sh : Shape, DecidableEq (LeafScratchSite sh)
  | .leaf w => inferInstanceAs (DecidableEq (Fin w))
  | .join _ _ _ l r => by
    haveI := instDecidableEqLeafScratchSite l
    haveI := instDecidableEqLeafScratchSite r
    exact inferInstanceAs (DecidableEq (LeafScratchSite l ⊕ LeafScratchSite r))

abbrev DoubleTipRanks (sh : Shape) (offers : ℕ) :=
  TreeSite sh ⊕ LeafScratchSite sh ⊕ Fin offers

def doubleTipPriceEmbedding (sh : Shape) (offers : ℕ) :
    (TreeSite sh ⊕ Fin offers) ↪ DoubleTipRanks sh offers :=
  sumRanks (Function.Embedding.refl _) ⟨Sum.inr, fun _ _ eq => Sum.inr.inj eq⟩

theorem double_tip_price_arrays_fair (sh : Shape) (offers : ℕ) :
    Fair (fun words : DoubleTipRanks sh offers → BitVec 256 =>
      treeOfferEquiv sh offers (words ∘ doubleTipPriceEmbedding sh offers)) :=
  (Fair.restrict (doubleTipPriceEmbedding sh offers)).comp (Fair.equiv (treeOfferEquiv sh offers))

section JointCylinders
variable {D : Finset Query} {A Y : Type} [Fintype A] [Fintype Y] [Nonempty Y]
    (E : (D → BitVec 256) → Prop)
    (sites : A → Finset D) (values : ∀ a, sites a → BitVec 256)
    (part : ∀ g, E g ↔ ∃ a, Cyl (sites a) (values a) g)
    (disjoint : ∀ a b g, Cyl (sites a) (values a) g → Cyl (sites b) (values b) g → a = b)

theorem expect_joint_cylinder_partition (F : (D → BitVec 256) × Y → ℝ) :
    (𝔼 p : (D → BitVec 256) × Y, if E p.1 then F p else 0) =
      ∑ a : A, (𝔼 p : (Unread (sites a) → BitVec 256) × Y,
        F (mergeCyl (sites a) (values a) p.1, p.2)) *
        (𝔼 g : D → BitVec 256, if Cyl (sites a) (values a) g then (1 : ℝ) else 0) := by
  calc
    _ = 𝔼 g : D → BitVec 256, if E g then (𝔼 y : Y, F (g,y)) else 0 := by
      rw [ex_prod]
      refine expect_congr rfl fun g _ => ?_
      by_cases entry : E g <;> simp [entry, Fintype.expect_const]
    _ = _ := by
      rw [expect_of_disjoint_cyl_partition E (fun a => Cyl (sites a) (values a)) part disjoint]
      refine sum_congr rfl fun a _ => ?_
      rw [expect_cyl_factor (sites a) (values a), ex_prod]

theorem expect_joint_cylinder_le (F : (D → BitVec 256) × Y → ℝ)
    (bound : A → ℝ)
    (localBound : ∀ a, (𝔼 p : (Unread (sites a) → BitVec 256) × Y,
      F (mergeCyl (sites a) (values a) p.1, p.2)) ≤ bound a) :
    (𝔼 p : (D → BitVec 256) × Y, if E p.1 then F p else 0) ≤
      ∑ a : A, bound a *
        (𝔼 g : D → BitVec 256, if Cyl (sites a) (values a) g then (1 : ℝ) else 0) := by
  rw [expect_joint_cylinder_partition E sites values part disjoint]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (localBound a) ?_
  exact expect_nonneg fun g _ => by split <;> norm_num

end JointCylinders

theorem expect_joint_ordinal_coupled_le {Q I Spare : Type}
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype Spare]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (horizon : ℕ)
    (F : (Q → BitVec 256) × ((I → BitVec 256) × Spare) → ℝ)
    (H : (I → BitVec 256) × Spare → ℝ)
    (dom : ∀ p, F p ≤ H ((ordinalCouple stepReq horizon (p.1, p.2.1)).2, p.2.2)) :
    (𝔼 p : (Q → BitVec 256) × ((I → BitVec 256) × Spare), F p) ≤
      𝔼 y : (I → BitVec 256) × Spare, H y := by
  let assoc := Equiv.prodAssoc (Q → BitVec 256) (I → BitVec 256) Spare
  let exchange := assoc.symm.trans
    ((Equiv.prodCongr (ordinalCoupleEquiv stepReq horizon) (Equiv.refl Spare)).trans assoc)
  calc
    _ ≤ 𝔼 p : (Q → BitVec 256) × ((I → BitVec 256) × Spare), H (exchange p).2 :=
      expect_le_expect fun p _ => dom p
    _ = 𝔼 p : (Q → BitVec 256) × ((I → BitVec 256) × Spare), H p.2 :=
      ex_equiv exchange (fun p => H p.2)
    _ = _ := ex_snd H

#print axioms shortage_miss_intersection
#print axioms rankArrays_old
#print axioms expect_old_ranks
#print axioms owner_tree_slots_card
#print axioms tree_site_card
#print axioms leaf_scratch_site_card
#print axioms owner_old_slot_count
#print axioms ht0_old_slot_count
#print axioms ht1_old_slot_count
#print axioms ht2_old_slot_count
#print axioms owner_installed_slot_count
#print axioms ht0_installed_slot_count
#print axioms later_installed_offer_limits
#print axioms owner_old_projection_fair
#print axioms ht0_old_projection_fair
#print axioms WShape_grow_eq_of_old_demand
#print axioms stage_residues_project
#print axioms disc_rank_residues_eq_cntS
#print axioms full_old_square_mod_one
#print axioms oldDemand_of_full_old_squares
#print axioms ht0_ideal_cost_eq_of_full_old_squares
#print axioms installed_owner_ranks_card
#print axioms installed_ht0_ranks_card
#print axioms installed_owner_price_tape_fair
#print axioms ht0_price_arrays_fair
#print axioms double_tip_price_arrays_fair
#print axioms expect_joint_cylinder_partition
#print axioms expect_joint_cylinder_le
#print axioms expect_joint_ordinal_coupled_le
end
end Alias29.U2752.LogCap.Price
