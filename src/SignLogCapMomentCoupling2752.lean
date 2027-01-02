import SignLogCapMomentOwnerCouple2752

/-! The joint stage split and corrected rank counts for CERT.3.2.6.C.
See StageCouplingSplit2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Uniform2752.SignSheet15 (stageCap stageLimit)
open Uniform2752.Trees (Shape ht0 ht1 ht2)
open Uniform2754.Calls (Width Half Quarter Band shape)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
open Classical

theorem stage_joint_succ_fail_split {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (E succ : X → Prop) (Good : X × Y → Prop) (cost : X → ℕ)
    (Y_succ Y_fail ordBound hardBound badCap failCap : ℝ)
    (hYs0 : 0 ≤ Y_succ) (hYf0 : 0 ≤ Y_fail) (hhard0 : 0 ≤ hardBound)
    (hord : (𝔼 p : X × Y, if E p.1 ∧ succ p.1 ∧ Good p then
      blockRate BUDGET_SIGN ^ cost p.1 else 0) ≤
        ordBound * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hhard : ∀ x, E x → blockRate BUDGET_SIGN ^ cost x ≤ hardBound)
    (hbad : (𝔼 p : X × Y, if E p.1 ∧ succ p.1 ∧ ¬ Good p then (1 : ℝ) else 0) ≤
      badCap * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hfail : (𝔼 p : X × Y, if E p.1 ∧ ¬ succ p.1 then (1 : ℝ) else 0) ≤
      failCap * (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    (𝔼 x : X, if E x then
      blockRate BUDGET_SIGN ^ cost x * (if succ x then Y_succ else Y_fail) else 0) ≤
    ((ordBound + hardBound * badCap) * Y_succ + (hardBound * failCap) * Y_fail) *
      (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
  have event : (𝔼 p : X × Y, if E p.1 then (1 : ℝ) else 0) =
      𝔼 x : X, if E x then (1 : ℝ) else 0 :=
    ex_fst (fun x : X => if E x then (1 : ℝ) else 0)
  have split := stage_succ_fail_split (fun p : X × Y => E p.1)
    (fun p : X × Y => succ p.1) Good (fun p : X × Y => cost p.1)
    Y_succ Y_fail ordBound hardBound badCap failCap hYs0 hYf0 hhard0
    (by simpa only [event] using hord) (fun p => hhard p.1)
    (by simpa only [event] using hbad) (by simpa only [event] using hfail)
  rw [event, ex_fst] at split
  exact split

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

#print axioms stage_joint_succ_fail_split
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
#print axioms expect_joint_cylinder_partition
#print axioms expect_joint_cylinder_le
#print axioms expect_joint_ordinal_coupled_le
end
end Alias29.U2752.LogCap.Price
