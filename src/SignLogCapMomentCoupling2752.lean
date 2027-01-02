import SignLogCapMomentStageBounds2752
import SignLogCapMomentOwnerCouple2752
import Uniform2754CallsDegrees
import SignLogOrderExtra2752

/-! # Repaired 4-Stage Enlarged Joint-Product Coupling (`CERT.3.2.6.C`, `RL-10`)

Implements the repaired enlarged joint-product 4-stage coupling (`ConcreteStageCoupling2752.md`,
`ConcreteStageCouplingAudit2752.md` #631, and `StageCouplingHorizons2752.md` #634):
* **§1 (`stage_joint_succ_fail_split`, `shortage_miss_intersection`,
  `expect_joint_cylinder_partition`, `expect_joint_cylinder_le`,
  `expect_joint_ordinal_coupled_le`, `expect_joint_ordinal_array_le`)**: lifts
  `stage_succ_fail_split` to `(D → BitVec 256) × Y_aux` without changing the outer physical
  `hstage0..3` interface, proves the independent `(G ∩ M(O_s))` failure-intersection bound
  `≤ badCap / 8192`, and transfers joint expectations across stopped coordinate cylinders.
* **§2 (`ExpandedOwnerSite`, `InstalledOwnerSite`, `LeafScratchSite`, `InstalledHT0Site`,
  `InstalledHT1Site`, `InstalledHT2Site`, `rankArrays`, and `#631`/`#634` count theorems)**:
  proves `#TreeSite sh = resCoords sh`, old-horizon counts (`779071/785439/804415` for Owner;
  `993926/1194537/1433359` for `HT0/HT1/HT2`), and enlarged `stageLimit` counts
  (`1213876/1220244/1239220` for Owner; `1198224` for `HT0`).
* **§3 (`OwnerAux`, `embedExpandedOwner`, `fair_embedExpandedOwner`,
  `owner_joint_cylinder_le`, `hstage0_of_joint_coupling`)**: projects the single enlarged
  `1,150,000`-offer Owner permutation onto `Expanded Node Ans w` with exact uniform marginal
  (`Fair`, `b = 1`) and prices per-cylinder carries `carry a < newCT 0` inside each cylinder
  via `owner_ideal_bound` before summing.
* **§4 (`ht_joint_cylinder_couple_le`, `hstage1_of_joint_coupling`,
  `hstage2_of_joint_coupling`, `hstage3_of_joint_coupling`)**: integrates out the `204,298`
  enlarged `HT0` coordinates and the `2,976`/`4,096` double-tip `LeafScratchSite` coordinates
  in `HT1`/`HT2` with `0` extra residue-density exponent (`b = htResidueDensity`).
* **§5 (`JointStageCouplings`, `hstages_of_joint_couplings`, `hcouple_4stages`)**: wires all
  four enlarged joint-product stage couplings directly into `hfresh_w_concrete`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
open Uniform2752.Digest (Mark History Place)
open Uniform2752.ChildRepair
open Uniform2752.Trees (Shape ht0 ht1 ht2)
open Uniform2752.Salt (reach G step Levels)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.CountScreen.Draw (accept layer)
open Uniform2753.CountScreen.Rates (hits)
open Uniform2752.SignSheet15
  (priceQ widthBlocks ordinaryPrice hardPrice stageCap stageLimit
   stageBadQ stageFailQ stageVetoQ stageA stageF quotes15 nextValAt rate15)
open Uniform2754.Calls
  (Width Fair Tape Expanded Half Quarter Band flawed needed shape limits)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
open Classical

/-! ## 1. Enlarged Joint-Product Split, Extra-Shortage Intersection, and Cylinder Transfer -/

/-- Enlarged joint-product expectation split (`ConcreteStageCoupling2752.md` Theorem 3.1):
evaluates `Good` (and the `hbad`/`hfail` defect covers) on `X × Y` while keeping `E`, `succ`,
`cost`, and the resulting stage inequality on unchanged physical `X`. -/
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

/-- Independent intersection bound for `(G ∩ M(O_s))` on one enlarged permutation
(`StageCouplingHorizons2752.md` #634): when sub-root shortage `short` on `Tree` has probability
`≤ 1 / 8192` (`SignLogOrderExtra2752.{owner_extra, ht0_extra}`) and old-horizon offer miss `miss`
on disjoint `Offers` has probability `≤ badCap`, their intersection has probability
`≤ badCap / 8192`. -/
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
    expect_nonneg fun _ _ => by split <;> norm_num
  calc
    _ ≤ (1 / 8192 : ℝ) * badCap := mul_le_mul hshort hmiss missNonneg (by norm_num)
    _ = badCap / 8192 := by ring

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
    _ = 𝔼 g : D → BitVec 256, if E g then (𝔼 y : Y, F (g, y)) else 0 := by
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
  exact expect_nonneg fun _ _ => by split <;> norm_num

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

theorem expect_joint_ordinal_array_le {Q I : Type}
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (horizon : ℕ)
    (F : (Q → BitVec 256) × (I → BitVec 256) → ℝ)
    (H : (I → BitVec 256) → ℝ)
    (dom : ∀ z₀ ω₀, F (z₀, ω₀) ≤ H (ordinalCouple stepReq horizon (z₀, ω₀)).2) :
    (𝔼 p : (Q → BitVec 256) × (I → BitVec 256), F p) ≤
      𝔼 ω : I → BitVec 256, H ω := by
  calc
    _ ≤ 𝔼 p : (Q → BitVec 256) × (I → BitVec 256),
          H (ordinalCoupleEquiv stepReq horizon p).2 :=
      expect_le_expect fun p _ => dom p.1 p.2
    _ = 𝔼 p : (Q → BitVec 256) × (I → BitVec 256), H p.2 :=
      ex_equiv (ordinalCoupleEquiv stepReq horizon) (fun p => H p.2)
    _ = _ := ex_snd H

/-! ## 2. Repaired `#631` / `#634` Coordinate Spaces, Projections, and Slot Counts -/

/-- Order-preserving per-site split between old ranks `Fin old` and enlarged ranks
`Fin (new - old)`. -/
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

/-- Coordinate restriction from `(I ⊕ J) → V` onto `I → V` is `Fair` (`b = 1`). -/
theorem fair_sum_inl {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [Nonempty V] :
    Fair (fun ω : I ⊕ J → V => fun i : I => ω (.inl i)) := by
  intro F
  haveI : Nonempty (J → V) := ⟨fun _ => Classical.arbitrary V⟩
  calc
    (𝔼 ω : I ⊕ J → V, F (fun i => ω (.inl i)))
        = 𝔼 p : (I → V) × (J → V), F p.1 :=
          ex_equiv (Equiv.sumArrowEquivProdArrow I J V) (fun p => F p.1)
    _ = 𝔼 a : I → V, F a := ex_fst F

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

/-- First-hash scratch coordinates at double-hash tips (`wt = 2`), one per leaf output. -/
def LeafScratchSite : Shape → Type
  | .leaf w => Fin w
  | .join _ _ _ l r => LeafScratchSite l ⊕ LeafScratchSite r

instance instFintypeLeafScratchSite : ∀ sh : Shape, Fintype (LeafScratchSite sh)
  | .leaf w => inferInstanceAs (Fintype (Fin w))
  | .join _ _ _ l r => by
    haveI := instFintypeLeafScratchSite l
    haveI := instFintypeLeafScratchSite r
    exact inferInstanceAs (Fintype (LeafScratchSite l ⊕ LeafScratchSite r))

instance instDecidableEqLeafScratchSite : ∀ sh : Shape, DecidableEq (LeafScratchSite sh)
  | .leaf w => inferInstanceAs (DecidableEq (Fin w))
  | .join _ _ _ l r => by
    haveI := instDecidableEqLeafScratchSite l
    haveI := instDecidableEqLeafScratchSite r
    exact inferInstanceAs (DecidableEq (LeafScratchSite l ⊕ LeafScratchSite r))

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

abbrev ExpandedOwnerSite (w : Width) : Type := OwnerSite w ⊕ Half w ⊕ Quarter w

abbrev OwnerExtraSite (w : Width) : Type :=
  Fin (2 * (stageCap 0 - 9667) + 4 * (2640 - 2319) + 8 * (1250 - 1183)) ⊕
    Fin (stageLimit 0 - (shape w).cap)

abbrev InstalledOwnerSite (w : Width) : Type := ExpandedOwnerSite w ⊕ OwnerExtraSite w

abbrev HT0OldSite : Type := TreeSite ht0 ⊕ Fin 898520

abbrev HT0ExtraSite : Type :=
  Fin (2 * (stageCap 1 - 10611) + 4 * (2540 - 2430)) ⊕ Fin (stageLimit 1 - 898520)

abbrev InstalledHT0Site : Type := HT0OldSite ⊕ HT0ExtraSite

abbrev InstalledHT1Site : Type := (TreeSite ht1 ⊕ Fin 1090041) ⊕ LeafScratchSite ht1

abbrev InstalledHT2Site : Type := (TreeSite ht2 ⊕ Fin 1328199) ⊕ LeafScratchSite ht2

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

theorem installed_owner_site_card (w : Width) :
    Fintype.card (InstalledOwnerSite w) = match w with
      | .w16 => 1213876 | .w32 => 1220244 | .w64 => 1239220 := by
  simp only [InstalledOwnerSite, OwnerExtraSite, Fintype.card_sum, Fintype.card_fin]
  rw [← add_assoc]
  exact owner_installed_slot_count w

theorem ht0_installed_slot_count :
    (Fintype.card (TreeSite ht0) + ht0.out) +
      (2 * (stageCap 1 - 10611) + 4 * (2540 - 2430)) +
      (stageLimit 1 - ht0.out) = 1198224 := by
  rw [ht0_old_slot_count] <;> decide +kernel

theorem installed_ht0_site_card : Fintype.card InstalledHT0Site = 1198224 := by
  simp only [InstalledHT0Site, HT0OldSite, HT0ExtraSite, Fintype.card_sum, Fintype.card_fin]
  rw [tree_site_card]
  decide +kernel

theorem installed_ht1_site_card : Fintype.card InstalledHT1Site = 1194537 := by
  simp only [InstalledHT1Site, Fintype.card_sum, Fintype.card_fin]
  rw [tree_site_card, leaf_scratch_site_card]
  decide +kernel

theorem installed_ht2_site_card : Fintype.card InstalledHT2Site = 1433359 := by
  simp only [InstalledHT2Site, Fintype.card_sum, Fintype.card_fin]
  rw [tree_site_card, leaf_scratch_site_card]
  decide +kernel

theorem later_installed_offer_limits :
    stageLimit 2 = ht1.out ∧ stageLimit 3 = ht2.out := by
  decide +kernel

/-! ## 3. `embedExpandedOwner` (`Fair` on `Expanded Node Ans w`) & Per-Cylinder Local-Carry `hstage0` -/

/-- Canonical inhabitant of `Orc Node Ans s` so `Tape Node Ans w` and `OwnerAux w` carry
explicit `Nonempty` instances. -/
def defaultOrc : ∀ s : Shp, Orc Node Ans s
  | .tip _ => ()
  | .join _ _ l r => ((defaultOrc l, fun _ => 0#256), (defaultOrc r, fun _ => 0#256))

def defaultOwnerTape (w : Width) : Tape Node Ans w :=
  (defaultOrc (shape w), fun _ => 0#256)

instance instNonemptyOwnerTape (w : Width) : Nonempty (Tape Node Ans w) :=
  ⟨defaultOwnerTape w⟩

/-- Enlarged Owner auxiliary space `(InstalledOwnerSite w → Ans) × Tape Node Ans w`. -/
abbrev OwnerAux (w : Width) : Type := (InstalledOwnerSite w → Ans) × Tape Node Ans w

instance instNonemptyOwnerAux (w : Width) : Nonempty (OwnerAux w) :=
  ⟨(fun _ => 0#256, defaultOwnerTape w)⟩

/-- Deterministic projection-and-fill embedding from the enlarged `stageLimit 0` auxiliary space
`OwnerAux w` onto `Expanded Node Ans w` (`ConcreteStageCoupling2752.md` §3.2). -/
def embedExpandedOwner (w : Width) (y : OwnerAux w) : Expanded Node Ans w :=
  let ω_old : ExpandedOwnerSite w → Ans := fun x => y.1 (.inl x)
  (embedOwnerTape w (fun x => ω_old (.inl x), y.2),
   (fun x => ω_old (.inr (.inl x)), fun x => ω_old (.inr (.inr x))))

/-- **Lemma 3.2 (`fair_embedExpandedOwner`)**: `embedExpandedOwner w` has exact uniform marginal
(`Fair`, `b = 1`) on `Expanded Node Ans w`. -/
theorem fair_embedExpandedOwner (w : Width) : Fair (embedExpandedOwner w) := by
  haveI : Nonempty Ans := ⟨0#256⟩
  have hproj : Fair (fun y : OwnerAux w =>
      (fun x : ExpandedOwnerSite w => y.1 (.inl x), y.2)) :=
    Fair.prod
      (fair_sum_inl (I := ExpandedOwnerSite w) (J := OwnerExtraSite w) (V := Ans))
      (fun _ => rfl)
  let e : ((ExpandedOwnerSite w → Ans) × Tape Node Ans w) ≃
      ((OwnerSite w → Ans) × Tape Node Ans w) × ((Half w → Ans) × (Quarter w → Ans)) :=
    { toFun := fun p =>
        (((fun x => p.1 (.inl x)), p.2),
         ((fun x => p.1 (.inr (.inl x))), (fun x => p.1 (.inr (.inr x)))))
      invFun := fun q =>
        (Sum.elim q.1.1 (Sum.elim q.2.1 q.2.2), q.1.2)
      left_inv := fun p => by
        rcases p with ⟨ω, sp⟩
        apply Prod.ext
        · funext x
          rcases x with x | (x | x) <;> rfl
        · rfl
      right_inv := fun q => by
        rcases q with ⟨⟨ω1, sp⟩, ⟨ω2, ω3⟩⟩
        rfl }
  have he : Fair e := fun F => ex_equiv e F
  have hmap : Fair (Prod.map (embedOwnerTape w)
      (@id ((Half w → Ans) × (Quarter w → Ans)))) :=
    Fair.prod (fair_embedOwnerTape w) (fun _ => rfl)
  exact hproj.comp (he.comp hmap)

theorem goodn_of_not_flawed {w : Width} {exp_tp : Expanded Node Ans w}
    (hnf : ¬ flawed merkleNodeOf rsd exp_tp) :
    Goodn merkleNodeOf rsd (shape w) exp_tp.1.1 := by
  by_contra hbad
  exact hnf (.inl hbad)

private theorem nextVal_nonneg' (j : Level) : (0 : ℝ) ≤ (nextValAt quotes15 j : ℝ) := by
  have hq : ∀ l : Fin 15, (0 : ℚ) ≤ nextValAt quotes15 l := by decide +kernel
  exact_mod_cast hq j

private theorem priceQ154_nonneg' : (0 : ℝ) ≤ (priceQ 154 : ℝ) := by
  have hq : (0 : ℚ) ≤ priceQ 154 := by decide +kernel
  exact_mod_cast hq

private theorem y0AtWidth_nonneg' (j : Level) (w : Width) : (0 : ℝ) ≤ (y0AtWidthQ j w : ℝ) := by
  have hq : ∀ l : Fin 15, ∀ u : Fin 3,
      (0 : ℚ) ≤ (priceQ (widthBlocks u) * ownerCoeffA0Q) * priceQ 154 +
        (priceQ (widthBlocks u) * ownerCoeffF0Q) * nextValAt quotes15 l := by decide +kernel
  unfold y0AtWidthQ ownerA0AtQ ownerF0AtQ
  exact_mod_cast hq j (widthIndex w)

private theorem y1AtWidth_nonneg' (j : Level) (w : Width) : (0 : ℝ) ≤ (y1AtWidthQ j w : ℝ) := by
  have h0 := y0AtWidth_nonneg' j w
  have hv := nextVal_nonneg' j
  have ha : (0 : ℝ) ≤ (stageA 1 : ℝ) := by
    have : (0 : ℚ) ≤ stageA 1 := by decide +kernel
    exact_mod_cast this
  have hf : (0 : ℝ) ≤ (stageF 1 : ℝ) := by
    have : (0 : ℚ) ≤ stageF 1 := by decide +kernel
    exact_mod_cast this
  unfold y1AtWidthQ
  push_cast
  positivity

private theorem y2AtWidth_nonneg' (j : Level) (w : Width) : (0 : ℝ) ≤ (y2AtWidthQ j w : ℝ) := by
  have h1 := y1AtWidth_nonneg' j w
  have hv := nextVal_nonneg' j
  have ha : (0 : ℝ) ≤ (stageA 2 : ℝ) := by
    have : (0 : ℚ) ≤ stageA 2 := by decide +kernel
    exact_mod_cast this
  have hf : (0 : ℝ) ≤ (stageF 2 : ℝ) := by
    have : (0 : ℚ) ≤ stageF 2 := by decide +kernel
    exact_mod_cast this
  unfold y2AtWidthQ
  push_cast
  positivity

/-- Per-cylinder enlarged joint Owner coupling bound (`ConcreteStageCoupling2752.md` Theorem 3.3):
prices that cylinder's own incoming carry `c₀ < newCT 0` inside the cylinder via
`owner_ideal_bound w` so the upper bound is independent of `c₀` before summing over cylinders. -/
theorem owner_joint_cylinder_le {D : Finset Query} (w : Width)
    (S_pre : Finset D) (v_pre : S_pre → Ans)
    (succ0 : (D → Ans) → Prop) (GoodJoint0 : (D → Ans) × OwnerAux w → Prop)
    (cost : (D → Ans) → ℕ)
    {c₀ : ℕ} (hc₀ : c₀ < newCT 0)
    (T_steps : ℕ)
    (stepReq : ℕ → List Ans → Option (Unread S_pre × InstalledOwnerSite w))
    (hdom : ∀ (z₀ : Unread S_pre → Ans) (y₀ : OwnerAux w),
      let g := mergeCyl S_pre v_pre z₀
      let ω := (ordinalCouple stepReq T_steps (z₀, y₀.1)).2
      let exp_tp := embedExpandedOwner w (ω, y₀.2)
      let acc := accept 0 c₀ (fun d => decide ((layer 0).Screened d))
      succ0 g → GoodJoint0 (g, y₀) →
      Goodn merkleNodeOf rsd (shape w) exp_tp.1.1 ∧
      cost g ≤ (ownerFixedBlocks w + 97) + needed merkleNodeOf rsd acc exp_tp.1) :
    let R := blockRate BUDGET_SIGN
    (𝔼 p : (Unread S_pre → Ans) × OwnerAux w,
      if succ0 (mergeCyl S_pre v_pre p.1) ∧ GoodJoint0 (mergeCyl S_pre v_pre p.1, p.2) then
        R ^ cost (mergeCyl S_pre v_pre p.1) else 0) ≤
    zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10 := by
  let R := blockRate BUDGET_SIGN
  let acc := accept 0 c₀ (fun d => decide ((layer 0).Screened d))
  have hR1 : 1 ≤ R := blockRate_one _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  haveI : Nonempty Ans := ⟨0#256⟩
  haveI : Nonempty ((Half w → Ans) × (Quarter w → Ans)) := ⟨(fun _ => 0#256, fun _ => 0#256)⟩
  let Gtp : Tape Node Ans w → ℝ := fun tp =>
    if Goodn merkleNodeOf rsd (shape w) tp.1 then R ^ needed merkleNodeOf rsd acc tp else 0
  let H : OwnerAux w → ℝ := fun y =>
    R ^ (ownerFixedBlocks w + 97) * Gtp (embedExpandedOwner w y).1
  have hcouple :
      (𝔼 p : (Unread S_pre → Ans) × OwnerAux w,
        if succ0 (mergeCyl S_pre v_pre p.1) ∧ GoodJoint0 (mergeCyl S_pre v_pre p.1, p.2) then
          R ^ cost (mergeCyl S_pre v_pre p.1) else 0) ≤
      𝔼 y : OwnerAux w, H y := by
    refine expect_joint_ordinal_coupled_le stepReq T_steps _ H fun p => ?_
    by_cases hsg : succ0 (mergeCyl S_pre v_pre p.1) ∧
        GoodJoint0 (mergeCyl S_pre v_pre p.1, p.2)
    · rw [if_pos hsg]
      obtain ⟨hgood, hle⟩ := hdom p.1 p.2 hsg.1 hsg.2
      dsimp only [H, Gtp]
      rw [if_pos hgood, ← pow_add]
      exact pow_le_pow_right₀ hR1 hle
    · rw [if_neg hsg]
      dsimp only [H, Gtp]
      refine mul_nonneg (pow_nonneg hR0 _) ?_
      split_ifs
      · exact pow_nonneg hR0 _
      · exact le_rfl
  have hfair :
      (𝔼 y : OwnerAux w, H y) =
      R ^ (ownerFixedBlocks w + 97) *
        Weighted.offered merkleNodeOf rsd Uniform2754.Owner.ftsWeight acc
          R (shape w) (limits w).length := by
    dsimp only [H]
    rw [← Finset.mul_expect]
    congr 1
    calc
      (𝔼 y : OwnerAux w, Gtp (embedExpandedOwner w y).1)
          = 𝔼 exp_tp : Expanded Node Ans w, Gtp exp_tp.1 :=
            fair_embedExpandedOwner w (fun exp_tp => Gtp exp_tp.1)
      _ = 𝔼 tp : Tape Node Ans w, Gtp tp := ex_fst Gtp
  exact (hcouple.trans_eq hfair).trans
    (owner_ideal_bound w merkleNodeOf rsd acc owner_bal_rsd (owner_accept_mean hc₀))

/-- **`CERT.3.2.6.1` Joint Owner Stage Bound (`hstage0_of_joint_coupling`)**: proves the exact
physical `hstage0` premise of `hfresh_w_concrete` on a `τHT0` fiber `d₀` from a cylinder
partition with **per-cylinder carries** `carry a < newCT 0`, an enlarged `InstalledOwnerSite w`
schedule, and joint `hbad`/`hfail` bounds on `(D → Ans) × OwnerAux w`. -/
theorem hstage0_of_joint_coupling {D : Finset Query} {α A : Type} [Fintype A]
    (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (w : Width) (st : StageTimes D)
    (succ3 succ2 succ1 succ0 : (D → BitVec 256) → Prop)
    (GoodJoint0 : (D → BitVec 256) × OwnerAux w → Prop)
    (d₀ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
      Fin (CYCLE_LIMIT + 1) × Tr D × Tr D × Tr D × Tr D)
    (S_pre : A → Finset D) (v_pre : ∀ a : A, S_pre a → Ans)
    (hpart :
      let E₀' := fun g => τHT0 s sk m st g = d₀ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
      ∀ g, E₀' g ↔ ∃ a, Cyl (S_pre a) (v_pre a) g)
    (hdisj : ∀ a b g, Cyl (S_pre a) (v_pre a) g → Cyl (S_pre b) (v_pre b) g → a = b)
    (carry : A → ℕ) (hcarry : ∀ a, carry a < newCT 0)
    (T_steps : A → ℕ)
    (stepReq : ∀ a : A, ℕ → List Ans → Option (Unread (S_pre a) × InstalledOwnerSite w))
    (hdom : ∀ a (z₀ : Unread (S_pre a) → Ans) (y₀ : OwnerAux w),
      let g := mergeCyl (S_pre a) (v_pre a) z₀
      let ω := (ordinalCouple (stepReq a) (T_steps a) (z₀, y₀.1)).2
      let exp_tp := embedExpandedOwner w (ω, y₀.2)
      let acc := accept 0 (carry a) (fun d => decide ((layer 0).Screened d))
      succ0 g → GoodJoint0 (g, y₀) →
      Goodn merkleNodeOf rsd (shape w) exp_tp.1.1 ∧
      costOwn s sk m st g ≤ (ownerFixedBlocks w + 97) + needed merkleNodeOf rsd acc exp_tp.1)
    (hhard : ∀ g, τHT0 s sk m st g = d₀ →
      transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      succ3 g → succ2 g → succ1 g →
      costOwn s sk m st g ≤ widthBlocks (widthIndex w) + 1250000)
    (hbad :
      let E₀' := fun g => τHT0 s sk m st g = d₀ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
      (𝔼 p : (D → BitVec 256) × OwnerAux w,
        if E₀' p.1 ∧ succ0 p.1 ∧ ¬ GoodJoint0 p then (1 : ℝ) else 0) ≤
      (stageBadQ 0 : ℝ) * (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0))
    (hfail :
      let E₀' := fun g => τHT0 s sk m st g = d₀ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
      (𝔼 p : (D → BitVec 256) × OwnerAux w,
        if E₀' p.1 ∧ ¬ succ0 p.1 then (1 : ℝ) else 0) ≤
      (stageFailQ 0 : ℝ) * (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0)) :
    let R := blockRate BUDGET_SIGN
    let E₀ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
    (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
      (if E₀ g then
        R ^ costOwn s sk m st g *
          (if succ0 g then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) else 0) ≤
    (y0AtWidthQ j w : ℝ) *
      (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
        (if E₀ g then (1 : ℝ) else 0) else 0) := by
  dsimp only
  let E₀' := fun g : D → BitVec 256 => τHT0 s sk m st g = d₀ ∧
    transcript s sk tree mark top i (m, g) = c ∧
    liveAt s sk tree mark i (m, g) = some j ∧
    kindAt s sk tree mark i (m, g) = .fresh ∧
    widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
  let ordBound : ℝ := zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10
  have hord :
      (𝔼 p : (D → BitVec 256) × OwnerAux w,
        if E₀' p.1 ∧ succ0 p.1 ∧ GoodJoint0 p then
          blockRate BUDGET_SIGN ^ costOwn s sk m st p.1 else 0) ≤
      ordBound * (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0) := by
    have hrew :
        (𝔼 p : (D → BitVec 256) × OwnerAux w,
          if E₀' p.1 ∧ succ0 p.1 ∧ GoodJoint0 p then
            blockRate BUDGET_SIGN ^ costOwn s sk m st p.1 else 0) =
        (𝔼 p : (D → BitVec 256) × OwnerAux w,
          if E₀' p.1 then
            (if succ0 p.1 ∧ GoodJoint0 p then
              blockRate BUDGET_SIGN ^ costOwn s sk m st p.1 else 0) else 0) :=
      expect_congr rfl fun p _ => by by_cases h1 : E₀' p.1 <;> simp [h1]
    rw [hrew]
    have hsum := expect_joint_cylinder_le (Y := OwnerAux w) E₀' S_pre v_pre hpart hdisj
      (fun p => if succ0 p.1 ∧ GoodJoint0 p then
        blockRate BUDGET_SIGN ^ costOwn s sk m st p.1 else 0)
      (fun _ => ordBound)
      (fun a => owner_joint_cylinder_le w (S_pre a) (v_pre a) succ0 GoodJoint0
        (costOwn s sk m st) (hcarry a) (T_steps a) (stepReq a) (hdom a))
    rw [← Finset.mul_sum,
      ← expect_of_disjoint_cyl_partition E₀' (fun a => Cyl (S_pre a) (v_pre a)) hpart hdisj] at hsum
    exact hsum
  have hhard0 : 0 ≤ zWidth w * (priceQ 1250000 : ℝ) :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans (owner_hard_pow_le w)
  have hhard_pt : ∀ g, E₀' g →
      blockRate BUDGET_SIGN ^ costOwn s sk m st g ≤ zWidth w * (priceQ 1250000 : ℝ) := by
    intro g hg
    have hc := hhard g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1
      hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2
    exact (pow_le_pow_right₀ (blockRate_one _) hc).trans (owner_hard_pow_le w)
  have hmain := stage_joint_succ_fail_split E₀' succ0 GoodJoint0 (costOwn s sk m st)
    (priceQ 154 : ℝ) (nextValAt quotes15 j : ℝ)
    ordBound (zWidth w * (priceQ 1250000 : ℝ)) (stageBadQ 0 : ℝ) (stageFailQ 0 : ℝ)
    priceQ154_nonneg' (nextVal_nonneg' j) hhard0 hord hhard_pt hbad hfail
  have hcoeff :
      ((ordBound + zWidth w * (priceQ 1250000 : ℝ) * (stageBadQ 0 : ℝ)) * (priceQ 154 : ℝ) +
       (zWidth w * (priceQ 1250000 : ℝ) * (stageFailQ 0 : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y0AtWidthQ j w : ℝ) := by
    unfold ordBound y0AtWidthQ ownerA0AtQ ownerF0AtQ ownerCoeffA0Q ownerCoeffF0Q zWidth
    push_cast
    ring
  rw [hcoeff] at hmain
  have heqL :
      (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g then
          blockRate BUDGET_SIGN ^ costOwn s sk m st g *
            (if succ0 g then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₀' g then
        blockRate BUDGET_SIGN ^ costOwn s sk m st g *
          (if succ0 g then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ)) else 0) :=
    expect_congr rfl fun g _ => by by_cases h1 : τHT0 s sk m st g = d₀ <;> simp [E₀', h1]
  have heqR :
      (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g then
          (1 : ℝ) else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0) :=
    expect_congr rfl fun g _ => by by_cases h1 : τHT0 s sk m st g = d₀ <;> simp [E₀', h1]
  rw [heqL, heqR]
  exact hmain

/-! ## 4. Enlarged `HT0` & Double-Tip Scratch `HT1`/`HT2` Joint Couplings (`hstage1..3`) -/

/-- Generic per-cylinder enlarged joint HT coupling (`ConcreteStageCoupling2752.md` Lemma 3.4):
couples into `((TreeSite sh ⊕ Fin O) ⊕ Extra) → BitVec 256`, integrates out `Extra → BitVec 256`
(enlarged `HT0ExtraSite` for `s = 1`, double-tip `LeafScratchSite sh` for `s = 2, 3`) with factor
`1` (`0` extra residue-density exponent), and bounds the ideal tree work moment via
`ex_tries`, `expect_resTree_density_le`, and `levels_root_step_le`. -/
theorem ht_joint_cylinder_couple_le {D : Finset Query} {Extra : Type}
    [Fintype Extra] [DecidableEq Extra]
    (S_pre : Finset D) (v_pre : S_pre → BitVec 256)
    {l c setup wt b C O : ℕ} {shL shR : Shape} {A B : List ℕ}
    (succ : (D → BitVec 256) → Prop)
    (GoodJoint : (D → BitVec 256) ×
      (((TreeSite (.join (b + 1) C O shL shR) ⊕ Fin O) ⊕ Extra) → BitVec 256) → Prop)
    (cost : (D → BitVec 256) → ℕ)
    (hl : l < 4) (hc : c < newCT l)
    (hvl : shL.valid = true) (hvr : shR.valid = true)
    (hl_out : shL.out = C) (hr_out : shR.out = C)
    (hmod : modsBounded (.join (b + 1) C O shL shR) = true)
    (hcnt : resCoords (.join (b + 1) C O shL shR) ≤ 1023 * 21976)
    (hL : Levels (blockRate BUDGET_SIGN) wt shL (ordinate A))
    (hR : Levels (blockRate BUDGET_SIGN) wt shR (ordinate B))
    (T_steps : ℕ)
    (stepReq : ℕ → List (BitVec 256) →
      Option (Unread S_pre × ((TreeSite (.join (b + 1) C O shL shR) ⊕ Fin O) ⊕ Extra)))
    (hcost : ∀ z₀ ω₀,
      let g := mergeCyl S_pre v_pre z₀
      let ω := (ordinalCouple stepReq T_steps (z₀, ω₀)).2
      let ω_old := fun x => ω (.inl x)
      let ω_tree := ansTreeEquiv (.join (b + 1) C O shL shR) (fun x => ω_old (.inl x))
      let ω_off := fun k : Fin O => ω_old (.inr k)
      let acc := accept l c (fun d => decide ((layer l).Screened d))
      let t_star := tries acc ω_off (List.finRange O)
      succ g → GoodJoint (g, ω₀) →
      cost g ≤ setup + t_star +
        WShape wt (.join (b + 1) C O shL shR)
          (resTreeOf (.join (b + 1) C O shL shR) ω_tree) t_star) :
    let R := blockRate BUDGET_SIGN
    (𝔼 p : (Unread S_pre → BitVec 256) ×
        (((TreeSite (.join (b + 1) C O shL shR) ⊕ Fin O) ⊕ Extra) → BitVec 256),
      if succ (mergeCyl S_pre v_pre p.1) ∧ GoodJoint (mergeCyl S_pre v_pre p.1, p.2) then
        R ^ cost (mergeCyl S_pre v_pre p.1) else 0) ≤
    htResidueDensity * (R ^ setup *
      geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t => R ^ t *
        step R (b + 1) C (ordinate A) (ordinate B) t)) := by
  let sh := Shape.join (b + 1) C O shL shR
  let R := blockRate BUDGET_SIGN
  have hR1 : 1 ≤ R := blockRate_one _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  haveI : Nonempty (BitVec 256) := ⟨0#256⟩
  let acc := accept l c (fun d => decide ((layer l).Screened d))
  let Ψ : (TreeSite sh ⊕ Fin O → BitVec 256) → ℝ := fun ω_old =>
    let ω_tree := ansTreeEquiv sh (fun x => ω_old (.inl x))
    let ω_off := fun k : Fin O => ω_old (.inr k)
    let t_star := tries acc ω_off (List.finRange O)
    R ^ (setup + t_star + WShape wt sh (resTreeOf sh ω_tree) t_star)
  have hcouple :
      (𝔼 p : (Unread S_pre → BitVec 256) × (((TreeSite sh ⊕ Fin O) ⊕ Extra) → BitVec 256),
        if succ (mergeCyl S_pre v_pre p.1) ∧ GoodJoint (mergeCyl S_pre v_pre p.1, p.2) then
          R ^ cost (mergeCyl S_pre v_pre p.1) else 0) ≤
      𝔼 ω : ((TreeSite sh ⊕ Fin O) ⊕ Extra) → BitVec 256, Ψ (fun x => ω (.inl x)) := by
    refine expect_joint_ordinal_array_le stepReq T_steps _ (fun ω => Ψ (fun x => ω (.inl x)))
      fun z₀ ω₀ => ?_
    by_cases hsg : succ (mergeCyl S_pre v_pre z₀) ∧ GoodJoint (mergeCyl S_pre v_pre z₀, ω₀)
    · rw [if_pos hsg]
      exact pow_le_pow_right₀ hR1 (hcost z₀ ω₀ hsg.1 hsg.2)
    · rw [if_neg hsg]
      exact pow_nonneg hR0 _
  have hproj :
      (𝔼 ω : ((TreeSite sh ⊕ Fin O) ⊕ Extra) → BitVec 256, Ψ (fun x => ω (.inl x))) =
      𝔼 ω_old : (TreeSite sh ⊕ Fin O) → BitVec 256, Ψ ω_old :=
    fair_sum_inl (I := TreeSite sh ⊕ Fin O) (J := Extra) (V := BitVec 256) Ψ
  let eSum : (TreeSite sh ⊕ Fin O → BitVec 256) ≃ AnsTree sh × (Fin O → BitVec 256) :=
    { toFun := fun ω => (ansTreeEquiv sh (fun x => ω (.inl x)), fun k => ω (.inr k))
      invFun := fun p => Sum.elim ((ansTreeEquiv sh).symm p.1) p.2
      left_inv := fun ω => by
        funext x
        rcases x with x | k
        · simp
        · rfl
      right_inv := fun p => by
        rcases p with ⟨t, o⟩
        simp }
  have hprod :
      (𝔼 ω_old : TreeSite sh ⊕ Fin O → BitVec 256, Ψ ω_old) =
      R ^ setup *
        (𝔼 ω_tree : AnsTree sh,
          𝔼 ω_off : Fin O → BitVec 256,
            R ^ tries acc ω_off (List.finRange O) *
              R ^ WShape wt sh (resTreeOf sh ω_tree) (tries acc ω_off (List.finRange O))) := by
    rw [← ex_equiv eSum.symm, ex_prod, Finset.mul_expect]
    refine Finset.expect_congr rfl fun ω_tree _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun ω_off _ => ?_
    simp only [Ψ, eSum, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
      Equiv.apply_symm_apply]
    rw [pow_add, pow_add, mul_assoc]
  have hx := screened_accept_mean hl hc
  have hx0 : 0 ≤ ((hits * (data l).screened : ℕ) : ℝ) / Tt := by positivity
  have hx1 : ((hits * (data l).screened : ℕ) : ℝ) / Tt ≤ 1 := by
    rw [← hx]
    have h1 : (𝔼 a : BitVec 256,
        if acc a then (1 : ℝ) else 0) ≤ 𝔼 _a : BitVec 256, (1 : ℝ) :=
      Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
    simpa [Fintype.expect_const] using h1
  have htries :
      (𝔼 ω_tree : AnsTree sh,
        𝔼 ω_off : Fin O → BitVec 256,
          R ^ tries acc ω_off (List.finRange O) *
            R ^ WShape wt sh (resTreeOf sh ω_tree) (tries acc ω_off (List.finRange O))) =
      geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
        R ^ t * (𝔼 ω_tree : AnsTree sh, R ^ WShape wt sh (resTreeOf sh ω_tree) t)) := by
    have hinner : ∀ ω_tree : AnsTree sh,
        (𝔼 ω_off : Fin O → BitVec 256,
          R ^ tries acc ω_off (List.finRange O) *
            R ^ WShape wt sh (resTreeOf sh ω_tree) (tries acc ω_off (List.finRange O))) =
        geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
          R ^ t * R ^ WShape wt sh (resTreeOf sh ω_tree) t) := fun ω_tree => by
      have h := ex_tries acc hx (List.finRange O) (List.nodup_finRange O)
        (fun t => R ^ t * R ^ WShape wt sh (resTreeOf sh ω_tree) t)
      simpa only [List.length_finRange] using h
    rw [Finset.expect_congr rfl fun ω_tree _ => hinner ω_tree, geo_ex]
    congr 1
    funext t
    rw [← Finset.mul_expect]
  have htree_le : ∀ t,
      (𝔼 ω_tree : AnsTree sh, R ^ WShape wt sh (resTreeOf sh ω_tree) t) ≤
      htResidueDensity * step R (b + 1) C (ordinate A) (ordinate B) t := fun t => by
    have h1 := expect_resTree_density_le hmod hcnt
      (fun ρ => R ^ WShape wt sh ρ t) (fun _ => pow_nonneg hR0 _)
    have h2 := levels_root_step_le hR1 hvl hvr hl_out hr_out hL hR t
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans one_le_htResidueDensity))
  have hgeo_le :
      geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
        R ^ t * (𝔼 ω_tree : AnsTree sh, R ^ WShape wt sh (resTreeOf sh ω_tree) t)) ≤
      htResidueDensity * geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
        R ^ t * step R (b + 1) C (ordinate A) (ordinate B) t) := by
    rw [← geo_smul]
    refine geo_mono hx0 hx1 O fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (htree_le t) (pow_nonneg hR0 t)
    linarith
  calc
    (𝔼 p : (Unread S_pre → BitVec 256) × (((TreeSite sh ⊕ Fin O) ⊕ Extra) → BitVec 256),
        if succ (mergeCyl S_pre v_pre p.1) ∧ GoodJoint (mergeCyl S_pre v_pre p.1, p.2) then
          R ^ cost (mergeCyl S_pre v_pre p.1) else 0)
        ≤ R ^ setup * geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
            R ^ t * (𝔼 ω_tree : AnsTree sh, R ^ WShape wt sh (resTreeOf sh ω_tree) t)) := by
          rw [← htries, ← hprod, ← hproj]; exact hcouple
    _ ≤ R ^ setup * (htResidueDensity * geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
          R ^ t * step R (b + 1) C (ordinate A) (ordinate B) t)) :=
          mul_le_mul_of_nonneg_left hgeo_le (pow_nonneg hR0 setup)
    _ = htResidueDensity * (R ^ setup * geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
          R ^ t * step R (b + 1) C (ordinate A) (ordinate B) t)) := by ring

/-- **`CERT.3.2.6.2` Joint HT0 Stage Bound (`hstage1_of_joint_coupling`)**: proves the exact
physical `hstage1` premise of `hfresh_w_concrete` on a `τHT1` fiber `d₁` from an enlarged
`InstalledHT0Site` (`1,198,224` slots) schedule and joint `hbad`/`hfail` bounds. -/
theorem hstage1_of_joint_coupling {D : Finset Query} {α A : Type} [Fintype A]
    (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (w : Width) (st : StageTimes D)
    (succ3 succ2 succ1 : (D → BitVec 256) → Prop)
    (GoodJoint1 : (D → BitVec 256) × (InstalledHT0Site → BitVec 256) → Prop)
    (d₁ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
      Tr D × Tr D × Tr D)
    (S_pre : A → Finset D) (v_pre : ∀ a : A, S_pre a → BitVec 256)
    (hpart :
      let E₁' := fun g => τHT1 s sk m st g = d₁ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
      ∀ g, E₁' g ↔ ∃ a, Cyl (S_pre a) (v_pre a) g)
    (hdisj : ∀ a b g, Cyl (S_pre a) (v_pre a) g → Cyl (S_pre b) (v_pre b) g → a = b)
    (carry : A → ℕ) (hcarry : ∀ a, carry a < newCT 1)
    (T_steps : A → ℕ)
    (stepReq : ∀ a : A, ℕ → List (BitVec 256) →
      Option (Unread (S_pre a) × InstalledHT0Site))
    (hcost : ∀ a z₀ ω₀,
      let g := mergeCyl (S_pre a) (v_pre a) z₀
      let ω := (ordinalCouple (stepReq a) (T_steps a) (z₀, ω₀)).2
      let ω_old := fun x => ω (.inl x)
      let ω_tree := ansTreeEquiv ht0 (fun x => ω_old (.inl x))
      let ω_off := fun k : Fin 898520 => ω_old (.inr k)
      let acc := accept 1 (carry a) (fun d => decide ((layer 1).Screened d))
      let t_star := tries acc ω_off (List.finRange 898520)
      succ1 g → GoodJoint1 (g, ω₀) →
      costHT0 s sk m st g ≤ 570411 + t_star + WShape 1 ht0 (resTreeOf ht0 ω_tree) t_star)
    (hhard : ∀ g, τHT1 s sk m st g = d₁ →
      transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      succ3 g → succ2 g → costHT0 s sk m st g ≤ 1870411)
    (hbad :
      let E₁' := fun g => τHT1 s sk m st g = d₁ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
      (𝔼 p : (D → BitVec 256) × (InstalledHT0Site → BitVec 256),
        if E₁' p.1 ∧ succ1 p.1 ∧ ¬ GoodJoint1 p then (1 : ℝ) else 0) ≤
      (stageBadQ 1 : ℝ) * (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0))
    (hfail :
      let E₁' := fun g => τHT1 s sk m st g = d₁ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
      (𝔼 p : (D → BitVec 256) × (InstalledHT0Site → BitVec 256),
        if E₁' p.1 ∧ ¬ succ1 p.1 then (1 : ℝ) else 0) ≤
      (stageFailQ 1 : ℝ) * (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0)) :
    let R := blockRate BUDGET_SIGN
    let E₁ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
    (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
      (if E₁ g then
        R ^ costHT0 s sk m st g *
          (if succ1 g then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) else 0) ≤
    (y1AtWidthQ j w : ℝ) *
      (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
        (if E₁ g then (1 : ℝ) else 0) else 0) := by
  dsimp only
  haveI : Nonempty (InstalledHT0Site → BitVec 256) := ⟨fun _ => 0#256⟩
  let E₁' := fun g : D → BitVec 256 => τHT1 s sk m st g = d₁ ∧
    transcript s sk tree mark top i (m, g) = c ∧
    liveAt s sk tree mark i (m, g) = some j ∧
    kindAt s sk tree mark i (m, g) = .fresh ∧
    widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
  have hR1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    change Alias29.Signing.rate 3744996 * S ≤ _; exact zS_rate.1
  have htabL := (Low2752T0.childL (blockRate BUDGET_SIGN) hR1 hzn).2
  have htabR := (Low2752T0.childR (blockRate BUDGET_SIGN) hR1 hzn).2
  have hvl : Low2752T0.c8.shape.valid = true := by decide
  have hl_out : Low2752T0.c8.shape.out = 10611 := by decide
  let rawBound : ℝ := htResidueDensity * (blockRate BUDGET_SIGN ^ 570411 *
    geo ((Low2752T0.J.B : ℝ) / Tt) 898520 (fun t => blockRate BUDGET_SIGN ^ t *
      step (blockRate BUDGET_SIGN) (Low2752T0.J.b + 1) Low2752T0.J.C
        (ordinate Low2752T0.c8.table) (ordinate Low2752T0.c8.table) t))
  let ordBound : ℝ :=
    (ordinaryPrice 1 : ℝ) * ((Uniform2752.CountScreen.data 1).multiplier : ℝ) / 10 ^ 10
  have hraw_le : rawBound ≤ ordBound :=
    ht0_salt_step_density_bound 898520 htResidueDensity
      (zero_le_one.trans one_le_htResidueDensity) le_rfl
  have hord :
      (𝔼 p : (D → BitVec 256) × (InstalledHT0Site → BitVec 256),
        if E₁' p.1 ∧ succ1 p.1 ∧ GoodJoint1 p then
          blockRate BUDGET_SIGN ^ costHT0 s sk m st p.1 else 0) ≤
      ordBound * (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0) := by
    have hrew :
        (𝔼 p : (D → BitVec 256) × (InstalledHT0Site → BitVec 256),
          if E₁' p.1 ∧ succ1 p.1 ∧ GoodJoint1 p then
            blockRate BUDGET_SIGN ^ costHT0 s sk m st p.1 else 0) =
        (𝔼 p : (D → BitVec 256) × (InstalledHT0Site → BitVec 256),
          if E₁' p.1 then
            (if succ1 p.1 ∧ GoodJoint1 p then
              blockRate BUDGET_SIGN ^ costHT0 s sk m st p.1 else 0) else 0) :=
      expect_congr rfl fun p _ => by by_cases h1 : E₁' p.1 <;> simp [h1]
    rw [hrew]
    have hsum := expect_joint_cylinder_le (Y := InstalledHT0Site → BitVec 256)
      E₁' S_pre v_pre hpart hdisj
      (fun p => if succ1 p.1 ∧ GoodJoint1 p then
        blockRate BUDGET_SIGN ^ costHT0 s sk m st p.1 else 0)
      (fun _ => ordBound) fun a => by
        have hcyl := ht_joint_cylinder_couple_le (Extra := HT0ExtraSite)
          (S_pre a) (v_pre a)
          (l := 1) (c := carry a) (setup := 570411) (wt := 1)
          (b := Low2752T0.J.b) (C := Low2752T0.J.C) (O := 898520)
          (shL := Low2752T0.c8.shape) (shR := Low2752T0.c8.shape)
          (A := Low2752T0.c8.table) (B := Low2752T0.c8.table)
          succ1 GoodJoint1 (costHT0 s sk m st)
          (by decide) (hcarry a) hvl hvl hl_out hl_out
          ht0_modsBounded ht0_resCoords_le htabL htabR
          (T_steps a) (stepReq a) (hcost a)
        rw [ht0_screened_B] at hcyl
        exact hcyl.trans hraw_le
    rw [← Finset.mul_sum,
      ← expect_of_disjoint_cyl_partition E₁' (fun a => Cyl (S_pre a) (v_pre a)) hpart hdisj] at hsum
    exact hsum
  have hhard0 : 0 ≤ (hardPrice 1 : ℝ) :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans ht0_hard_pow_le
  have hhard_pt : ∀ g, E₁' g → blockRate BUDGET_SIGN ^ costHT0 s sk m st g ≤ (hardPrice 1 : ℝ) := by
    intro g hg
    exact (pow_le_pow_right₀ (blockRate_one _)
      (hhard g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2)).trans
      ht0_hard_pow_le
  have hmain := stage_joint_succ_fail_split E₁' succ1 GoodJoint1 (costHT0 s sk m st)
    (y0AtWidthQ j w : ℝ) (nextValAt quotes15 j : ℝ)
    ordBound (hardPrice 1 : ℝ) (stageBadQ 1 : ℝ) (stageFailQ 1 : ℝ)
    (y0AtWidth_nonneg' j w) (nextVal_nonneg' j) hhard0 hord hhard_pt hbad hfail
  have hcoeff :
      ((ordBound + (hardPrice 1 : ℝ) * (stageBadQ 1 : ℝ)) * (y0AtWidthQ j w : ℝ) +
       ((hardPrice 1 : ℝ) * (stageFailQ 1 : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y1AtWidthQ j w : ℝ) := by
    unfold ordBound y1AtWidthQ stageA stageF
    simp only [Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte]
    push_cast
    ring
  rw [hcoeff] at hmain
  have heqL :
      (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g then
          blockRate BUDGET_SIGN ^ costHT0 s sk m st g *
            (if succ1 g then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₁' g then
        blockRate BUDGET_SIGN ^ costHT0 s sk m st g *
          (if succ1 g then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ)) else 0) :=
    expect_congr rfl fun g _ => by by_cases h1 : τHT1 s sk m st g = d₁ <;> simp [E₁', h1]
  have heqR :
      (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g then
          (1 : ℝ) else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0) :=
    expect_congr rfl fun g _ => by by_cases h1 : τHT1 s sk m st g = d₁ <;> simp [E₁', h1]
  rw [heqL, heqR]
  exact hmain

/-- **`CERT.3.2.6.3` Joint HT1 Stage Bound (`hstage2_of_joint_coupling`)**: proves the exact
physical `hstage2` premise of `hfresh_w_concrete` on a `τHT2` fiber `d₂` from an
`InstalledHT1Site` (`1,194,537` slots including `2,976` double-tip scratch slots) schedule. -/
theorem hstage2_of_joint_coupling {D : Finset Query} {α A : Type} [Fintype A]
    (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (w : Width) (st : StageTimes D)
    (succ3 succ2 : (D → BitVec 256) → Prop)
    (GoodJoint2 : (D → BitVec 256) × (InstalledHT1Site → BitVec 256) → Prop)
    (d₂ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Tr D × Tr D)
    (S_pre : A → Finset D) (v_pre : ∀ a : A, S_pre a → BitVec 256)
    (hpart :
      let E₂' := fun g => τHT2 s sk m st g = d₂ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g
      ∀ g, E₂' g ↔ ∃ a, Cyl (S_pre a) (v_pre a) g)
    (hdisj : ∀ a b g, Cyl (S_pre a) (v_pre a) g → Cyl (S_pre b) (v_pre b) g → a = b)
    (carry : A → ℕ) (hcarry : ∀ a, carry a < newCT 2)
    (T_steps : A → ℕ)
    (stepReq : ∀ a : A, ℕ → List (BitVec 256) →
      Option (Unread (S_pre a) × InstalledHT1Site))
    (hcost : ∀ a z₀ ω₀,
      let g := mergeCyl (S_pre a) (v_pre a) z₀
      let ω := (ordinalCouple (stepReq a) (T_steps a) (z₀, ω₀)).2
      let ω_old := fun x => ω (.inl x)
      let ω_tree := ansTreeEquiv ht1 (fun x => ω_old (.inl x))
      let ω_off := fun k : Fin 1090041 => ω_old (.inr k)
      let acc := accept 2 (carry a) (fun d => decide ((layer 2).Screened d))
      let t_star := tries acc ω_off (List.finRange 1090041)
      succ2 g → GoodJoint2 (g, ω₀) →
      costHT1 s sk m st g ≤ 917683 + t_star + WShape 2 ht1 (resTreeOf ht1 ω_tree) t_star)
    (hhard : ∀ g, τHT2 s sk m st g = d₂ →
      transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      succ3 g → costHT1 s sk m st g ≤ 2210765)
    (hbad :
      let E₂' := fun g => τHT2 s sk m st g = d₂ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g
      (𝔼 p : (D → BitVec 256) × (InstalledHT1Site → BitVec 256),
        if E₂' p.1 ∧ succ2 p.1 ∧ ¬ GoodJoint2 p then (1 : ℝ) else 0) ≤
      (stageBadQ 2 : ℝ) * (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0))
    (hfail :
      let E₂' := fun g => τHT2 s sk m st g = d₂ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g
      (𝔼 p : (D → BitVec 256) × (InstalledHT1Site → BitVec 256),
        if E₂' p.1 ∧ ¬ succ2 p.1 then (1 : ℝ) else 0) ≤
      ((stageBadQ 2 + stageVetoQ 2 : ℚ) : ℝ) *
        (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0)) :
    let R := blockRate BUDGET_SIGN
    let E₂ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g
    (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
      (if E₂ g then
        R ^ costHT1 s sk m st g *
          (if succ2 g then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) else 0) ≤
    (y2AtWidthQ j w : ℝ) *
      (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
        (if E₂ g then (1 : ℝ) else 0) else 0) := by
  dsimp only
  haveI : Nonempty (InstalledHT1Site → BitVec 256) := ⟨fun _ => 0#256⟩
  let E₂' := fun g : D → BitVec 256 => τHT2 s sk m st g = d₂ ∧
    transcript s sk tree mark top i (m, g) = c ∧
    liveAt s sk tree mark i (m, g) = some j ∧
    kindAt s sk tree mark i (m, g) = .fresh ∧
    widthAt s sk tree mark i (m, g) = w ∧ succ3 g
  have hR1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    change Alias29.Signing.rate 3744996 * S ≤ _; exact zS_rate.1
  have htabL := (Low2752T1.childL (blockRate BUDGET_SIGN) hR1 hzn).2
  have htabR := (Low2752T1.childR (blockRate BUDGET_SIGN) hR1 hzn).2
  have hvl : Low2752T1.c9.shape.valid = true := by decide
  have hvr : Low2752T1.c16.shape.valid = true := by decide
  have hl_out : Low2752T1.c9.shape.out = 9270 := by decide
  have hr_out : Low2752T1.c16.shape.out = 9270 := by decide
  let rawBound : ℝ := htResidueDensity * (blockRate BUDGET_SIGN ^ 917683 *
    geo ((Low2752T1.J.B : ℝ) / Tt) 1090041 (fun t => blockRate BUDGET_SIGN ^ t *
      step (blockRate BUDGET_SIGN) (Low2752T1.J.b + 1) Low2752T1.J.C
        (ordinate Low2752T1.c9.table) (ordinate Low2752T1.c16.table) t))
  let ordBound : ℝ :=
    (ordinaryPrice 2 : ℝ) * ((Uniform2752.CountScreen.data 2).multiplier : ℝ) / 10 ^ 10
  have hraw_le : rawBound ≤ ordBound :=
    ht1_salt_step_density_bound 1090041 htResidueDensity
      (zero_le_one.trans one_le_htResidueDensity) le_rfl
  have hord :
      (𝔼 p : (D → BitVec 256) × (InstalledHT1Site → BitVec 256),
        if E₂' p.1 ∧ succ2 p.1 ∧ GoodJoint2 p then
          blockRate BUDGET_SIGN ^ costHT1 s sk m st p.1 else 0) ≤
      ordBound * (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0) := by
    have hrew :
        (𝔼 p : (D → BitVec 256) × (InstalledHT1Site → BitVec 256),
          if E₂' p.1 ∧ succ2 p.1 ∧ GoodJoint2 p then
            blockRate BUDGET_SIGN ^ costHT1 s sk m st p.1 else 0) =
        (𝔼 p : (D → BitVec 256) × (InstalledHT1Site → BitVec 256),
          if E₂' p.1 then
            (if succ2 p.1 ∧ GoodJoint2 p then
              blockRate BUDGET_SIGN ^ costHT1 s sk m st p.1 else 0) else 0) :=
      expect_congr rfl fun p _ => by by_cases h1 : E₂' p.1 <;> simp [h1]
    rw [hrew]
    have hsum := expect_joint_cylinder_le (Y := InstalledHT1Site → BitVec 256)
      E₂' S_pre v_pre hpart hdisj
      (fun p => if succ2 p.1 ∧ GoodJoint2 p then
        blockRate BUDGET_SIGN ^ costHT1 s sk m st p.1 else 0)
      (fun _ => ordBound) fun a => by
        have hcyl := ht_joint_cylinder_couple_le (Extra := LeafScratchSite ht1)
          (S_pre a) (v_pre a)
          (l := 2) (c := carry a) (setup := 917683) (wt := 2)
          (b := Low2752T1.J.b) (C := Low2752T1.J.C) (O := 1090041)
          (shL := Low2752T1.c9.shape) (shR := Low2752T1.c16.shape)
          (A := Low2752T1.c9.table) (B := Low2752T1.c16.table)
          succ2 GoodJoint2 (costHT1 s sk m st)
          (by decide) (hcarry a) hvl hvr hl_out hr_out
          ht1_modsBounded ht1_resCoords_le htabL htabR
          (T_steps a) (stepReq a) (hcost a)
        rw [ht1_screened_B] at hcyl
        exact hcyl.trans hraw_le
    rw [← Finset.mul_sum,
      ← expect_of_disjoint_cyl_partition E₂' (fun a => Cyl (S_pre a) (v_pre a)) hpart hdisj] at hsum
    exact hsum
  have hhard0 : 0 ≤ (hardPrice 2 : ℝ) :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans ht1_hard_pow_le
  have hhard_pt : ∀ g, E₂' g → blockRate BUDGET_SIGN ^ costHT1 s sk m st g ≤ (hardPrice 2 : ℝ) := by
    intro g hg
    exact (pow_le_pow_right₀ (blockRate_one _)
      (hhard g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2)).trans ht1_hard_pow_le
  have hmain := stage_joint_succ_fail_split E₂' succ2 GoodJoint2 (costHT1 s sk m st)
    (y1AtWidthQ j w : ℝ) (nextValAt quotes15 j : ℝ)
    ordBound (hardPrice 2 : ℝ) (stageBadQ 2 : ℝ) ((stageBadQ 2 + stageVetoQ 2 : ℚ) : ℝ)
    (y1AtWidth_nonneg' j w) (nextVal_nonneg' j) hhard0 hord hhard_pt hbad hfail
  have hcoeff :
      ((ordBound + (hardPrice 2 : ℝ) * (stageBadQ 2 : ℝ)) * (y1AtWidthQ j w : ℝ) +
       ((hardPrice 2 : ℝ) * ((stageBadQ 2 + stageVetoQ 2 : ℚ) : ℝ)) *
         (nextValAt quotes15 j : ℝ)) =
      (y2AtWidthQ j w : ℝ) := by
    unfold ordBound y2AtWidthQ stageA stageF
    simp only [show ¬ ((2 : Fin 4).val < 2) by decide, ↓reduceIte]
    push_cast
    ring
  rw [hcoeff] at hmain
  have heqL :
      (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g then
          blockRate BUDGET_SIGN ^ costHT1 s sk m st g *
            (if succ2 g then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₂' g then
        blockRate BUDGET_SIGN ^ costHT1 s sk m st g *
          (if succ2 g then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ)) else 0) :=
    expect_congr rfl fun g _ => by by_cases h1 : τHT2 s sk m st g = d₂ <;> simp [E₂', h1]
  have heqR :
      (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g then
          (1 : ℝ) else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0) :=
    expect_congr rfl fun g _ => by by_cases h1 : τHT2 s sk m st g = d₂ <;> simp [E₂', h1]
  rw [heqL, heqR]
  exact hmain

/-- **`CERT.3.2.6.4` Joint HT2 Stage Bound (`hstage3_of_joint_coupling`)**: proves the exact
physical `hstage3` premise of `hfresh_w_concrete` on the scan fiber `c` from an
`InstalledHT2Site` (`1,433,359` slots including `4,096` double-tip scratch slots) schedule. -/
theorem hstage3_of_joint_coupling {D : Finset Query} {α A : Type} [Fintype A]
    (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (q₀ : D) (mk : Mark) (fs : History Place) (w : Width) (st : StageTimes D)
    (succ3 : (D → BitVec 256) → Prop)
    (GoodJoint3 : (D → BitVec 256) × (InstalledHT2Site → BitVec 256) → Prop)
    (hsub : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w)
    (S_pre : A → Finset D) (v_pre : ∀ a : A, S_pre a → BitVec 256)
    (hpart :
      let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w
      ∀ g, E₃ g ↔ ∃ a, Cyl (S_pre a) (v_pre a) g)
    (hdisj : ∀ a b g, Cyl (S_pre a) (v_pre a) g → Cyl (S_pre b) (v_pre b) g → a = b)
    (carry : A → ℕ) (hcarry : ∀ a, carry a < newCT 3)
    (T_steps : A → ℕ)
    (stepReq : ∀ a : A, ℕ → List (BitVec 256) →
      Option (Unread (S_pre a) × InstalledHT2Site))
    (hcost : ∀ a z₀ ω₀,
      let g := mergeCyl (S_pre a) (v_pre a) z₀
      let ω := (ordinalCouple (stepReq a) (T_steps a) (z₀, ω₀)).2
      let ω_old := fun x => ω (.inl x)
      let ω_tree := ansTreeEquiv ht2 (fun x => ω_old (.inl x))
      let ω_off := fun k : Fin 1328199 => ω_old (.inr k)
      let acc := accept 3 (carry a) (fun d => decide ((layer 3).Screened d))
      let t_star := tries acc ω_off (List.finRange 1328199)
      succ3 g → GoodJoint3 (g, ω₀) →
      costHT2 s sk m st g ≤ 570411 + t_star + WShape 2 ht2 (resTreeOf ht2 ω_tree) t_star)
    (hhard : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      costHT2 s sk m st g ≤ 2100739)
    (hbad :
      let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w
      (𝔼 p : (D → BitVec 256) × (InstalledHT2Site → BitVec 256),
        if E₃ p.1 ∧ succ3 p.1 ∧ ¬ GoodJoint3 p then (1 : ℝ) else 0) ≤
      (stageBadQ 3 : ℝ) * (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0))
    (hfail :
      let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w
      (𝔼 p : (D → BitVec 256) × (InstalledHT2Site → BitVec 256),
        if E₃ p.1 ∧ ¬ succ3 p.1 then (1 : ℝ) else 0) ≤
      ((stageBadQ 3 + stageVetoQ 3 : ℚ) : ℝ) *
        (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0)) :
    let R := blockRate BUDGET_SIGN
    let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w
    (𝔼 g : D → BitVec 256, if E₃ g then
      R ^ costHT2 s sk m st g *
        (if succ3 g then (y2AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
     else 0) ≤
    (y3AtWidthQ j w : ℝ) *
      (𝔼 g : D → BitVec 256, if transcript s sk tree mark top i (m, g) = c ∧
        Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w then (1 : ℝ) else 0) := by
  dsimp only
  haveI : Nonempty (InstalledHT2Site → BitVec 256) := ⟨fun _ => 0#256⟩
  let E₃ := fun g : D → BitVec 256 => transcript s sk tree mark top i (m, g) = c ∧
    liveAt s sk tree mark i (m, g) = some j ∧
    kindAt s sk tree mark i (m, g) = .fresh ∧
    widthAt s sk tree mark i (m, g) = w
  have hR1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    change Alias29.Signing.rate 3744996 * S ≤ _; exact zS_rate.1
  have htabL := (Low2752T2.childL (blockRate BUDGET_SIGN) hR1 hzn).2
  have htabR := (Low2752T2.childR (blockRate BUDGET_SIGN) hR1 hzn).2
  have hvl : Low2752T2.c8.shape.valid = true := by decide
  have hl_out : Low2752T2.c8.shape.out = 10988 := by decide
  let rawBound : ℝ := htResidueDensity * (blockRate BUDGET_SIGN ^ 570411 *
    geo ((Low2752T2.J.B : ℝ) / Tt) 1328199 (fun t => blockRate BUDGET_SIGN ^ t *
      step (blockRate BUDGET_SIGN) (Low2752T2.J.b + 1) Low2752T2.J.C
        (ordinate Low2752T2.c8.table) (ordinate Low2752T2.c8.table) t))
  let ordBound : ℝ :=
    (ordinaryPrice 3 : ℝ) * ((Uniform2752.CountScreen.data 3).multiplier : ℝ) / 10 ^ 10
  have hraw_le : rawBound ≤ ordBound :=
    ht2_salt_step_density_bound 1328199 htResidueDensity
      (zero_le_one.trans one_le_htResidueDensity) le_rfl
  have hord :
      (𝔼 p : (D → BitVec 256) × (InstalledHT2Site → BitVec 256),
        if E₃ p.1 ∧ succ3 p.1 ∧ GoodJoint3 p then
          blockRate BUDGET_SIGN ^ costHT2 s sk m st p.1 else 0) ≤
      ordBound * (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0) := by
    have hrew :
        (𝔼 p : (D → BitVec 256) × (InstalledHT2Site → BitVec 256),
          if E₃ p.1 ∧ succ3 p.1 ∧ GoodJoint3 p then
            blockRate BUDGET_SIGN ^ costHT2 s sk m st p.1 else 0) =
        (𝔼 p : (D → BitVec 256) × (InstalledHT2Site → BitVec 256),
          if E₃ p.1 then
            (if succ3 p.1 ∧ GoodJoint3 p then
              blockRate BUDGET_SIGN ^ costHT2 s sk m st p.1 else 0) else 0) :=
      expect_congr rfl fun p _ => by by_cases h1 : E₃ p.1 <;> simp [h1]
    rw [hrew]
    have hsum := expect_joint_cylinder_le (Y := InstalledHT2Site → BitVec 256)
      E₃ S_pre v_pre hpart hdisj
      (fun p => if succ3 p.1 ∧ GoodJoint3 p then
        blockRate BUDGET_SIGN ^ costHT2 s sk m st p.1 else 0)
      (fun _ => ordBound) fun a => by
        have hcyl := ht_joint_cylinder_couple_le (Extra := LeafScratchSite ht2)
          (S_pre a) (v_pre a)
          (l := 3) (c := carry a) (setup := 570411) (wt := 2)
          (b := Low2752T2.J.b) (C := Low2752T2.J.C) (O := 1328199)
          (shL := Low2752T2.c8.shape) (shR := Low2752T2.c8.shape)
          (A := Low2752T2.c8.table) (B := Low2752T2.c8.table)
          succ3 GoodJoint3 (costHT2 s sk m st)
          (by decide) (hcarry a) hvl hvl hl_out hl_out
          ht2_modsBounded ht2_resCoords_le htabL htabR
          (T_steps a) (stepReq a) (hcost a)
        rw [ht2_screened_B] at hcyl
        exact hcyl.trans hraw_le
    rw [← Finset.mul_sum,
      ← expect_of_disjoint_cyl_partition E₃ (fun a => Cyl (S_pre a) (v_pre a)) hpart hdisj] at hsum
    exact hsum
  have hhard0 : 0 ≤ (hardPrice 3 : ℝ) :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans ht2_hard_pow_le
  have hhard_pt : ∀ g, E₃ g → blockRate BUDGET_SIGN ^ costHT2 s sk m st g ≤ (hardPrice 3 : ℝ) := by
    intro g hg
    exact (pow_le_pow_right₀ (blockRate_one _)
      (hhard g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)).trans ht2_hard_pow_le
  have hmain := stage_joint_succ_fail_split E₃ succ3 GoodJoint3 (costHT2 s sk m st)
    (y2AtWidthQ j w : ℝ) (nextValAt quotes15 j : ℝ)
    ordBound (hardPrice 3 : ℝ) (stageBadQ 3 : ℝ) ((stageBadQ 3 + stageVetoQ 3 : ℚ) : ℝ)
    (y2AtWidth_nonneg' j w) (nextVal_nonneg' j) hhard0 hord hhard_pt hbad hfail
  have hcoeff :
      ((ordBound + (hardPrice 3 : ℝ) * (stageBadQ 3 : ℝ)) * (y2AtWidthQ j w : ℝ) +
       ((hardPrice 3 : ℝ) * ((stageBadQ 3 + stageVetoQ 3 : ℚ) : ℝ)) *
         (nextValAt quotes15 j : ℝ)) =
      (y3AtWidthQ j w : ℝ) := by
    unfold ordBound y3AtWidthQ stageA stageF
    simp only [show ¬ ((3 : Fin 4).val < 2) by decide, ↓reduceIte]
    push_cast
    ring
  rw [hcoeff] at hmain
  have hE3_le :
      (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0) ≤
      (𝔼 g : D → BitVec 256, if transcript s sk tree mark top i (m, g) = c ∧
        Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w then (1 : ℝ) else 0) := by
    refine expect_le_expect fun g _ => ?_
    by_cases hg : E₃ g
    · have hs := hsub g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      simp [hg, hg.1, hs]
    · simp only [if_neg hg]
      split_ifs <;> norm_num
  have hy3_0 : 0 ≤ (y3AtWidthQ j w : ℝ) := by
    rw [y3AtWidth_eq_aff]
    exact freshAff_nonneg j w
  exact hmain.trans (mul_le_mul_of_nonneg_left hE3_le hy3_0)

/-! ## 5. Combined 4-Stage Enlarged Joint-Product Coupling Assembly (`hcouple_4stages`, `CERT.3.2.6.C`) -/

abbrev Tau0Type (D : Finset Query) : Type :=
  Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
    Fin (CYCLE_LIMIT + 1) × Tr D × Tr D × Tr D × Tr D

abbrev Tau1Type (D : Finset Query) : Type :=
  Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
    Tr D × Tr D × Tr D

abbrev Tau2Type (D : Finset Query) : Type :=
  Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Tr D × Tr D

/-- Bundled 4-stage enlarged joint-product cylinder schedules and joint defect bounds feeding
`hcouple_4stages` (`CERT.3.2.6.C`). -/
structure JointStageCouplings {D : Finset Query} {α : Type}
    (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (top : OracleComp HashSpec α) (m : Message) (i : ℕ) (j : Level)
    (c : Tr D) (q₀ : D) (mk : Mark) (fs : History Place) (w : Width)
    (st : StageTimes D) (succ3 succ2 succ1 succ0 : (D → BitVec 256) → Prop) where
  -- Stage 0 (Owner, enlarged `InstalledOwnerSite w` + `Tape Node Ans w`, per-cylinder carry)
  A₀ : Tau0Type D → Type
  instFin0 : ∀ d₀, Fintype (A₀ d₀)
  GoodJoint0 : Tau0Type D → (D → BitVec 256) × OwnerAux w → Prop
  S_pre0 : ∀ d₀, A₀ d₀ → Finset D
  v_pre0 : ∀ d₀ (a : A₀ d₀), S_pre0 d₀ a → Ans
  hpart0 : ∀ d₀ g,
    (τHT0 s sk m st g = d₀ ∧ transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧ kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g) ↔
    ∃ a, Cyl (S_pre0 d₀ a) (v_pre0 d₀ a) g
  hdisj0 : ∀ d₀ a b g,
    Cyl (S_pre0 d₀ a) (v_pre0 d₀ a) g → Cyl (S_pre0 d₀ b) (v_pre0 d₀ b) g → a = b
  carry0 : ∀ d₀, A₀ d₀ → ℕ
  hcarry0 : ∀ d₀ a, carry0 d₀ a < newCT 0
  T_steps0 : ∀ d₀, A₀ d₀ → ℕ
  stepReq0 : ∀ d₀ (a : A₀ d₀), ℕ → List Ans →
    Option (Unread (S_pre0 d₀ a) × InstalledOwnerSite w)
  hdom0 : ∀ d₀ a (z₀ : Unread (S_pre0 d₀ a) → Ans) (y₀ : OwnerAux w),
    let g := mergeCyl (S_pre0 d₀ a) (v_pre0 d₀ a) z₀
    let ω := (ordinalCouple (stepReq0 d₀ a) (T_steps0 d₀ a) (z₀, y₀.1)).2
    let exp_tp := embedExpandedOwner w (ω, y₀.2)
    let acc := accept 0 (carry0 d₀ a) (fun d => decide ((layer 0).Screened d))
    succ0 g → GoodJoint0 d₀ (g, y₀) →
    Goodn merkleNodeOf rsd (shape w) exp_tp.1.1 ∧
    costOwn s sk m st g ≤ (ownerFixedBlocks w + 97) + needed merkleNodeOf rsd acc exp_tp.1
  hhard0 : ∀ d₀ g, τHT0 s sk m st g = d₀ →
    transcript s sk tree mark top i (m, g) = c →
    liveAt s sk tree mark i (m, g) = some j →
    kindAt s sk tree mark i (m, g) = .fresh →
    widthAt s sk tree mark i (m, g) = w →
    succ3 g → succ2 g → succ1 g →
    costOwn s sk m st g ≤ widthBlocks (widthIndex w) + 1250000
  hbad0 : ∀ d₀,
    let E₀' := fun g => τHT0 s sk m st g = d₀ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
    (𝔼 p : (D → BitVec 256) × OwnerAux w,
      if E₀' p.1 ∧ succ0 p.1 ∧ ¬ GoodJoint0 d₀ p then (1 : ℝ) else 0) ≤
    (stageBadQ 0 : ℝ) * (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0)
  hfail0 : ∀ d₀,
    let E₀' := fun g => τHT0 s sk m st g = d₀ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
    (𝔼 p : (D → BitVec 256) × OwnerAux w,
      if E₀' p.1 ∧ ¬ succ0 p.1 then (1 : ℝ) else 0) ≤
    (stageFailQ 0 : ℝ) * (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0)
  -- Stage 1 (HT0, enlarged `InstalledHT0Site`)
  A₁ : Tau1Type D → Type
  instFin1 : ∀ d₁, Fintype (A₁ d₁)
  GoodJoint1 : Tau1Type D → (D → BitVec 256) × (InstalledHT0Site → BitVec 256) → Prop
  S_pre1 : ∀ d₁, A₁ d₁ → Finset D
  v_pre1 : ∀ d₁ (a : A₁ d₁), S_pre1 d₁ a → BitVec 256
  hpart1 : ∀ d₁ g,
    (τHT1 s sk m st g = d₁ ∧ transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧ kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g) ↔
    ∃ a, Cyl (S_pre1 d₁ a) (v_pre1 d₁ a) g
  hdisj1 : ∀ d₁ a b g,
    Cyl (S_pre1 d₁ a) (v_pre1 d₁ a) g → Cyl (S_pre1 d₁ b) (v_pre1 d₁ b) g → a = b
  carry1 : ∀ d₁, A₁ d₁ → ℕ
  hcarry1 : ∀ d₁ a, carry1 d₁ a < newCT 1
  T_steps1 : ∀ d₁, A₁ d₁ → ℕ
  stepReq1 : ∀ d₁ (a : A₁ d₁), ℕ → List (BitVec 256) →
    Option (Unread (S_pre1 d₁ a) × InstalledHT0Site)
  hcost1 : ∀ d₁ a z₀ ω₀,
    let g := mergeCyl (S_pre1 d₁ a) (v_pre1 d₁ a) z₀
    let ω := (ordinalCouple (stepReq1 d₁ a) (T_steps1 d₁ a) (z₀, ω₀)).2
    let ω_old := fun x => ω (.inl x)
    let ω_tree := ansTreeEquiv ht0 (fun x => ω_old (.inl x))
    let ω_off := fun k : Fin 898520 => ω_old (.inr k)
    let acc := accept 1 (carry1 d₁ a) (fun d => decide ((layer 1).Screened d))
    let t_star := tries acc ω_off (List.finRange 898520)
    succ1 g → GoodJoint1 d₁ (g, ω₀) →
    costHT0 s sk m st g ≤ 570411 + t_star + WShape 1 ht0 (resTreeOf ht0 ω_tree) t_star
  hhard1 : ∀ d₁ g, τHT1 s sk m st g = d₁ →
    transcript s sk tree mark top i (m, g) = c →
    liveAt s sk tree mark i (m, g) = some j →
    kindAt s sk tree mark i (m, g) = .fresh →
    widthAt s sk tree mark i (m, g) = w →
    succ3 g → succ2 g → costHT0 s sk m st g ≤ 1870411
  hbad1 : ∀ d₁,
    let E₁' := fun g => τHT1 s sk m st g = d₁ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
    (𝔼 p : (D → BitVec 256) × (InstalledHT0Site → BitVec 256),
      if E₁' p.1 ∧ succ1 p.1 ∧ ¬ GoodJoint1 d₁ p then (1 : ℝ) else 0) ≤
    (stageBadQ 1 : ℝ) * (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0)
  hfail1 : ∀ d₁,
    let E₁' := fun g => τHT1 s sk m st g = d₁ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
    (𝔼 p : (D → BitVec 256) × (InstalledHT0Site → BitVec 256),
      if E₁' p.1 ∧ ¬ succ1 p.1 then (1 : ℝ) else 0) ≤
    (stageFailQ 1 : ℝ) * (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0)
  -- Stage 2 (HT1, double-tip `InstalledHT1Site`)
  A₂ : Tau2Type D → Type
  instFin2 : ∀ d₂, Fintype (A₂ d₂)
  GoodJoint2 : Tau2Type D → (D → BitVec 256) × (InstalledHT1Site → BitVec 256) → Prop
  S_pre2 : ∀ d₂, A₂ d₂ → Finset D
  v_pre2 : ∀ d₂ (a : A₂ d₂), S_pre2 d₂ a → BitVec 256
  hpart2 : ∀ d₂ g,
    (τHT2 s sk m st g = d₂ ∧ transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧ kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g) ↔
    ∃ a, Cyl (S_pre2 d₂ a) (v_pre2 d₂ a) g
  hdisj2 : ∀ d₂ a b g,
    Cyl (S_pre2 d₂ a) (v_pre2 d₂ a) g → Cyl (S_pre2 d₂ b) (v_pre2 d₂ b) g → a = b
  carry2 : ∀ d₂, A₂ d₂ → ℕ
  hcarry2 : ∀ d₂ a, carry2 d₂ a < newCT 2
  T_steps2 : ∀ d₂, A₂ d₂ → ℕ
  stepReq2 : ∀ d₂ (a : A₂ d₂), ℕ → List (BitVec 256) →
    Option (Unread (S_pre2 d₂ a) × InstalledHT1Site)
  hcost2 : ∀ d₂ a z₀ ω₀,
    let g := mergeCyl (S_pre2 d₂ a) (v_pre2 d₂ a) z₀
    let ω := (ordinalCouple (stepReq2 d₂ a) (T_steps2 d₂ a) (z₀, ω₀)).2
    let ω_old := fun x => ω (.inl x)
    let ω_tree := ansTreeEquiv ht1 (fun x => ω_old (.inl x))
    let ω_off := fun k : Fin 1090041 => ω_old (.inr k)
    let acc := accept 2 (carry2 d₂ a) (fun d => decide ((layer 2).Screened d))
    let t_star := tries acc ω_off (List.finRange 1090041)
    succ2 g → GoodJoint2 d₂ (g, ω₀) →
    costHT1 s sk m st g ≤ 917683 + t_star + WShape 2 ht1 (resTreeOf ht1 ω_tree) t_star
  hhard2 : ∀ d₂ g, τHT2 s sk m st g = d₂ →
    transcript s sk tree mark top i (m, g) = c →
    liveAt s sk tree mark i (m, g) = some j →
    kindAt s sk tree mark i (m, g) = .fresh →
    widthAt s sk tree mark i (m, g) = w →
    succ3 g → costHT1 s sk m st g ≤ 2210765
  hbad2 : ∀ d₂,
    let E₂' := fun g => τHT2 s sk m st g = d₂ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g
    (𝔼 p : (D → BitVec 256) × (InstalledHT1Site → BitVec 256),
      if E₂' p.1 ∧ succ2 p.1 ∧ ¬ GoodJoint2 d₂ p then (1 : ℝ) else 0) ≤
    (stageBadQ 2 : ℝ) * (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0)
  hfail2 : ∀ d₂,
    let E₂' := fun g => τHT2 s sk m st g = d₂ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g
    (𝔼 p : (D → BitVec 256) × (InstalledHT1Site → BitVec 256),
      if E₂' p.1 ∧ ¬ succ2 p.1 then (1 : ℝ) else 0) ≤
    ((stageBadQ 2 + stageVetoQ 2 : ℚ) : ℝ) *
      (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0)
  -- Stage 3 (HT2, double-tip `InstalledHT2Site`)
  A₃ : Type
  instFin3 : Fintype A₃
  GoodJoint3 : (D → BitVec 256) × (InstalledHT2Site → BitVec 256) → Prop
  S_pre3 : A₃ → Finset D
  v_pre3 : ∀ a : A₃, S_pre3 a → BitVec 256
  hpart3 : ∀ g,
    (transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w) ↔
    ∃ a, Cyl (S_pre3 a) (v_pre3 a) g
  hdisj3 : ∀ a b g,
    Cyl (S_pre3 a) (v_pre3 a) g → Cyl (S_pre3 b) (v_pre3 b) g → a = b
  carry3 : A₃ → ℕ
  hcarry3 : ∀ a, carry3 a < newCT 3
  T_steps3 : A₃ → ℕ
  stepReq3 : ∀ a : A₃, ℕ → List (BitVec 256) →
    Option (Unread (S_pre3 a) × InstalledHT2Site)
  hcost3 : ∀ a z₀ ω₀,
    let g := mergeCyl (S_pre3 a) (v_pre3 a) z₀
    let ω := (ordinalCouple (stepReq3 a) (T_steps3 a) (z₀, ω₀)).2
    let ω_old := fun x => ω (.inl x)
    let ω_tree := ansTreeEquiv ht2 (fun x => ω_old (.inl x))
    let ω_off := fun k : Fin 1328199 => ω_old (.inr k)
    let acc := accept 3 (carry3 a) (fun d => decide ((layer 3).Screened d))
    let t_star := tries acc ω_off (List.finRange 1328199)
    succ3 g → GoodJoint3 (g, ω₀) →
    costHT2 s sk m st g ≤ 570411 + t_star + WShape 2 ht2 (resTreeOf ht2 ω_tree) t_star
  hhard3 : ∀ g, transcript s sk tree mark top i (m, g) = c →
    liveAt s sk tree mark i (m, g) = some j →
    kindAt s sk tree mark i (m, g) = .fresh →
    widthAt s sk tree mark i (m, g) = w →
    costHT2 s sk m st g ≤ 2100739
  hbad3 :
    let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w
    (𝔼 p : (D → BitVec 256) × (InstalledHT2Site → BitVec 256),
      if E₃ p.1 ∧ succ3 p.1 ∧ ¬ GoodJoint3 p then (1 : ℝ) else 0) ≤
    (stageBadQ 3 : ℝ) * (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0)
  hfail3 :
    let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w
    (𝔼 p : (D → BitVec 256) × (InstalledHT2Site → BitVec 256),
      if E₃ p.1 ∧ ¬ succ3 p.1 then (1 : ℝ) else 0) ≤
    ((stageBadQ 3 + stageVetoQ 3 : ℚ) : ℝ) *
      (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0)

/-- **`CERT.3.2.6.C` (`hcouple_4stages`)**: combines `hstage0_of_joint_coupling`,
`hstage1_of_joint_coupling`, `hstage2_of_joint_coupling`, and `hstage3_of_joint_coupling`
with `hfresh_w_concrete` to establish the fresh-scan signing moment bound on `msgTrace`
with zero physical-only `Good` quantifier defects. -/
theorem hcouple_4stages {D : Finset Query} {α : Type}
    (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (q₀ : D) (b₀ : ℕ) (mk : Mark) (fs : History Place) (w : Width)
    (st : StageTimes D) (succ3 succ2 succ1 succ0 : (D → BitVec 256) → Prop)
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    (hclass : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      scanQuery s sk i (m, g) = q₀.val ∧
      mark (m, g) = mk ∧
      fsAt s sk tree mark i (m, g) = fs ∧
      runBlocks s sk (m, g) (st.tScan g).val ≤ b₀ + 1)
    (hstop : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      (¬ succ3 g → costHT1 s sk m st g = 0 ∧ costHT0 s sk m st g = 0 ∧
        costOwn s sk m st g = 0 ∧ costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → ¬ succ2 g → costHT0 s sk m st g = 0 ∧ costOwn s sk m st g = 0 ∧
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → ¬ succ1 g → costOwn s sk m st g = 0 ∧
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → succ1 g → ¬ succ0 g →
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → succ1 g → succ0 g →
        costTerm s sk tree mark m i st g ≤ 154 ∧
        liveAt s sk tree mark (i + 1) (m, g) = none))
    (jc : JointStageCouplings s sk tree mark top m i j c q₀ mk fs w st succ3 succ2 succ1 succ0) :
    let t := msgTrace s sk tree mark m
      (sheetInner sheet15Flow (fun k g => feeAt s sk tree mark k (m, g))
        (fun k g => liveAt s sk tree mark k (m, g)))
    (𝔼 g : D → BitVec 256, if transcript s sk tree mark top i (m, g) = c then
      (if liveAt s sk tree mark i (m, g) = some j ∧
          kindAt s sk tree mark i (m, g) = .fresh ∧
          widthAt s sk tree mark i (m, g) = w
       then quote sheet15Flow t (i + 1) g else 0) else 0) ≤
    (blockRate BUDGET_SIGN ^ b₀ * (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) *
      (𝔼 g : D → BitVec 256,
        if transcript s sk tree mark top i (m, g) = c ∧
          Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w
        then (1 : ℝ) else 0) := by
  have hsub : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w := by
    intro g hc hl hk hw
    obtain ⟨hq, hmk, hfs, _⟩ := hclass g hc hl hk hw
    have hpk : physKind s sk tree mark i (m, g) = .fresh w :=
      (kindAt_fresh_iff s sk tree mark i (m, g) w).mp ⟨hk, hw⟩
    have hrep : scanReply s sk i (m, g) = g q₀ := by
      unfold scanReply hashOf
      rw [hq, extend, dif_pos q₀.property]
    rw [← hmk, ← hfs, ← hrep]
    exact hpk
  exact hfresh_w_concrete s sk tree mark top m c q₀ b₀ mk fs w st
    succ3 succ2 succ1 succ0 hcov hclass hstop
    (fun d₀ => by
      haveI := jc.instFin0 d₀
      exact hstage0_of_joint_coupling s sk tree mark top m c w st
        succ3 succ2 succ1 succ0 (jc.GoodJoint0 d₀) d₀
        (jc.S_pre0 d₀) (jc.v_pre0 d₀) (jc.hpart0 d₀) (jc.hdisj0 d₀)
        (jc.carry0 d₀) (jc.hcarry0 d₀) (jc.T_steps0 d₀) (jc.stepReq0 d₀)
        (jc.hdom0 d₀) (jc.hhard0 d₀) (jc.hbad0 d₀) (jc.hfail0 d₀))
    (fun d₁ => by
      haveI := jc.instFin1 d₁
      exact hstage1_of_joint_coupling s sk tree mark top m c w st
        succ3 succ2 succ1 (jc.GoodJoint1 d₁) d₁
        (jc.S_pre1 d₁) (jc.v_pre1 d₁) (jc.hpart1 d₁) (jc.hdisj1 d₁)
        (jc.carry1 d₁) (jc.hcarry1 d₁) (jc.T_steps1 d₁) (jc.stepReq1 d₁)
        (jc.hcost1 d₁) (jc.hhard1 d₁) (jc.hbad1 d₁) (jc.hfail1 d₁))
    (fun d₂ => by
      haveI := jc.instFin2 d₂
      exact hstage2_of_joint_coupling s sk tree mark top m c w st
        succ3 succ2 (jc.GoodJoint2 d₂) d₂
        (jc.S_pre2 d₂) (jc.v_pre2 d₂) (jc.hpart2 d₂) (jc.hdisj2 d₂)
        (jc.carry2 d₂) (jc.hcarry2 d₂) (jc.T_steps2 d₂) (jc.stepReq2 d₂)
        (jc.hcost2 d₂) (jc.hhard2 d₂) (jc.hbad2 d₂) (jc.hfail2 d₂))
    (by
      haveI := jc.instFin3
      exact hstage3_of_joint_coupling s sk tree mark top m c q₀ mk fs w st
        succ3 jc.GoodJoint3 hsub
        jc.S_pre3 jc.v_pre3 jc.hpart3 jc.hdisj3
        jc.carry3 jc.hcarry3 jc.T_steps3 jc.stepReq3
        jc.hcost3 jc.hhard3 jc.hbad3 jc.hfail3)

#print axioms stage_joint_succ_fail_split
#print axioms shortage_miss_intersection
#print axioms expect_joint_cylinder_partition
#print axioms expect_joint_cylinder_le
#print axioms expect_joint_ordinal_coupled_le
#print axioms expect_joint_ordinal_array_le
#print axioms rankArrays_old
#print axioms expect_old_ranks
#print axioms fair_sum_inl
#print axioms owner_tree_slots_card
#print axioms tree_site_card
#print axioms leaf_scratch_site_card
#print axioms owner_old_slot_count
#print axioms ht0_old_slot_count
#print axioms ht1_old_slot_count
#print axioms ht2_old_slot_count
#print axioms owner_installed_slot_count
#print axioms installed_owner_site_card
#print axioms ht0_installed_slot_count
#print axioms installed_ht0_site_card
#print axioms installed_ht1_site_card
#print axioms installed_ht2_site_card
#print axioms later_installed_offer_limits
#print axioms fair_embedExpandedOwner
#print axioms goodn_of_not_flawed
#print axioms owner_joint_cylinder_le
#print axioms hstage0_of_joint_coupling
#print axioms ht_joint_cylinder_couple_le
#print axioms hstage1_of_joint_coupling
#print axioms hstage2_of_joint_coupling
#print axioms hstage3_of_joint_coupling
#print axioms hcouple_4stages

end
end Alias29.U2752.LogCap.Price
