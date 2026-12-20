import Uniform2754HighSourceOrderedEventOrdTransferReach
import Uniform2754HighSourceOrderedEventOrdTransferRows

/-! A concrete chain. The opening is its actual prefix mass and the
last transition keeps only the visible requests. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass
local instance : DecidableEq RequestRow := Classical.typeDecidableEq _

variable (R : ℕ → Slice) (b : ℕ → ℚ) (E : ForestMass.Field)

def prefixMass : ℕ → RequestRow → ℝ
  | 0, x => if x = blankRow then 1 else 0
  | t+1, y => ∑ x ∈ reachable R t, prefixMass t x * exactEdge R b E t x y

def closeAt (s : Finset RequestRow) (x : RequestRow) (U : Slice) :=
  if pureWord U ∈ s then
    exactEdge R b E 44 x (pureWord U) *
      ∏ i ∈ U, E 44 i * PinFlow.marked b (twoDays 44 x (pureWord U)) 45 i
  else 0

def terminalCost := closeAt R b E (reachable R 45)

theorem close_eq (s : Finset RequestRow) (x : RequestRow) (U : Slice)
    (h : pureWord U ∈ s) : closeAt R b E s x U =
      exactEdge R b E 44 x (pureWord U) *
        ∏ i ∈ U, E 44 i * PinFlow.marked b (twoDays 44 x (pureWord U)) 45 i :=
  if_pos h

private theorem copy_pos {α : Type} [DecidableEq α] {s : List α} {x : α} (h : x ∈ s) :
    1 ≤ (copies s x : ℝ) := by
  have hm : x ∈ s.filter fun a => decide (a = x) := List.mem_filter.mpr ⟨h,by simp⟩
  have hh : 1 ≤ copies s x := List.length_pos_of_mem hm
  exact_mod_cast hh

theorem empty_edge (t : ℕ) : 1 ≤ exactEdge R b E t blankRow blankRow := by
  have hw (P : Finset Pin) : localWeight b P E t blankRow = 1 := by
    simp [localWeight,blankRow,pureWord]
  rw [exactEdge,hw,one_mul]
  exact copy_pos (skip_all R _ _)

variable (hb : ∀ s, 0 ≤ b s) (he : ∀ s i, 0 ≤ E s i)
include hb he

theorem prefix_nn (t : ℕ) (x : RequestRow) : 0 ≤ prefixMass R b E t x := by
  induction t generalizing x with
  | zero => rw [prefixMass]; split <;> norm_num
  | succ t ih =>
    rw [prefixMass]
    exact sum_nonneg fun y _ => mul_nonneg (ih y) (edge_nn R b E t y x hb he)

theorem prefix_blank (t : ℕ) : 1 ≤ prefixMass R b E t blankRow := by
  induction t with
  | zero => simp [prefixMass]
  | succ t ih =>
    rw [prefixMass]
    refine le_trans ?_ (single_le_sum (f := fun x => prefixMass R b E t x *
      exactEdge R b E t x blankRow) (fun x _ =>
      mul_nonneg (prefix_nn R b E hb he t x) (edge_nn R b E t x blankRow hb he))
      (reachable_blank R t))
    exact one_le_mul_of_one_le_of_one_le ih (empty_edge R b E t)

theorem terminal_nn (x : RequestRow) (U : Slice) : 0 ≤ terminalCost R b E x U := by
  unfold terminalCost closeAt
  split
  · refine mul_nonneg (edge_nn R b E _ _ _ hb he) (prod_nonneg fun i _ => mul_nonneg (he _ _) ?_)
    unfold PinFlow.marked
    have := hb 45
    positivity
  · exact le_rfl

omit hb he in
def exactChain (hb : ∀ s, 0 ≤ b s) (he : ∀ s i, 0 ≤ E s i) : RequestChain RequestRow where
  states := reachable R
  visible := RequestRow.marks
  initial := prefixMass R b E 10
  edge := exactEdge R b E
  finish := terminalCost R b E
  initial_nn := prefix_nn R b E hb he 10
  edge_nn := fun t x y => edge_nn R b E t x y hb he
  finish_nn := terminal_nn R b E hb he

attribute [local irreducible] reachable prefixMass

omit hb he in
theorem terminal_blank : 1 ≤ terminalCost R b E blankRow ∅ := by
  have aux (s : Finset RequestRow) (h : pureWord ∅ ∈ s) : 1 ≤ closeAt R b E s blankRow ∅ := by
    rw [close_eq R b E s blankRow ∅ h,prod_empty,mul_one]
    exact empty_edge R b E 44
  exact aux (reachable R 45) (reachable_blank R 45)

omit hb he in
def exactEmpty (hb : ∀ s, 0 ≤ b s) (he : ∀ s i, 0 ≤ E s i) :
    (exactChain R b E hb he).EmptyRoute 34 where
  state := fun _ => blankRow
  valid := fun t _ _ => reachable_blank R t
  blank := fun _ _ _ => rfl
  start := prefix_blank R b E hb he 10
  step := fun t _ _ => empty_edge R b E t
  last := terminal_blank R b E

#print axioms exactEmpty
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! Discharge the forest-side obligations for the concrete chain. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass
attribute [local irreducible] reachable prefixMass

variable (R : ℕ → Slice) (b : ℕ → ℚ) (E : ForestMass.Field)
  (hb : ∀ s, 0 ≤ b s) (he : ∀ s i, 0 ≤ E s i)
local notation "D" => exactChain R b E hb he

theorem early_exact (f : ℕ → Slice) (hf : f 0 = ∅) :
    EarlyPrices D f (prefixMass R b E) := by
  constructor
  · change (reachable R 0).filter (fun y => f 0 = y.marks) = _
    rw [reachable]
    simp [hf,blankRow,pureWord]
  · rw [prefixMass,if_pos (show pureWord ∅ = blankRow from rfl)]
  · exact fun t _ x _ => prefix_nn R b E hb he t x
  · intro t _ y _
    rw [prefixMass.eq_2]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun x _ _ => mul_nonneg (prefix_nn R b E hb he t x) (edge_nn R b E t x y hb he)
  · exact fun _ _ => le_rfl

theorem exact_counts (P : Finset Pin) (f : ℕ → Slice)
    (hf : ∀ t i, (t,i) ∈ P ↔ i ∈ f t)
    (hp : ∀ t, pairedSlice (f t))
    (hz : ∀ t, t < 10 → f t = ∅) :
    CountBounds R b P E D f := by
  refine ⟨⟨_,early_exact R b E hb he f (hz 0 (by decide))⟩,?_,?_⟩
  · intro t _ x hx hv
    have h : ∀ i, (t,i) ∈ P ↔ i ∈ x.marks := by rw [← hv]; exact hf t
    constructor
    · intro y hy hy'
      have k : ∀ i, (t+1,i) ∈ P ↔ i ∈ y.marks := by rw [← hy']; exact hf _
      exact reaches R t hx hy h k (hy' ▸ hp _) (fun ht => hy'.symm.trans (hz _ ht))
    · intro y _ hy'
      have k : ∀ i, (t+1,i) ∈ P ↔ i ∈ y.marks := by rw [← hy']; exact hf _
      exact (edge_eq R b P E t x y h k).symm.le
  · intro x _ hx
    have aux (s : Finset RequestRow) (h : pureWord (f 45) ∈ s) :
        exactEdge R b E 44 x (pureWord (f 45)) *
        (∏ i ∈ f 45, E 44 i * PinFlow.marked b P 45 i) ≤ closeAt R b E s x (f 45) := by
      rw [close_eq R b E s _ _ h]
      have k (i : Site) : (45,i) ∈ twoDays 44 x (pureWord (f 45)) ↔ i ∈ f 45 :=
        day1 44 x (pureWord (f 45)) i
      simp only [PinFlow.marked,hf,k,le_refl]
    exact aux (reachable R 45) hx

theorem history_counts {N : ℕ} (Y : Family N) (hy : Y ∈ middle R N 36) :
    CountBounds R b (pinsOf 0 Y) E D (readDay Y) := by
  apply exact_counts R b E hb he _ _ (ForestCert.pin_day Y)
  · intro t
    have h := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2.2
    unfold readDay
    split
    next ht => exact fun i hi => (h ⟨t,ht⟩ i hi).2
    · simp [pairedSlice]
  · intro t ht
    have h := (mem_filter.mp (mem_filter.mp hy).1).2
    unfold readDay
    split
    next hu => exact h ⟨t,hu⟩ (Nat.le_of_lt_succ ht)
    · rfl

#print axioms history_counts
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! The only remaining input to the joint target is an incoming-price
certificate for the explicitly defined reachable chain. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace ForestCert.WordDP
open ForestMass ForestJoint RequestForest
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
local notation "P" => parameters large wide z
local notation "R" => fullRoots path w
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S


private theorem row_b (t : ℕ) : 0 ≤ B t := le_max_right _ _
private theorem row_e : ∀ t i, 0 ≤ e t i :=
  bearing_nonneg (rateOK large wide z) (row_b large wide z)
    (table_nonneg (rateOK large wide z) (show ∀ s, 0 ≤ A s from fun _ => le_max_right _ _) (row_b large wide z) 46)

def model : RequestChain RequestRow :=
  exactChain R B e (row_b large wide z) (row_e large wide z w path)

def PriceInput : Prop := ∃ π : (model large wide z w path).Prices 34, π.bound ≤ 26/21

theorem count_of_price (h : PriceInput large wide z w path) :
    Nonempty (CountCertificate large wide z w path) := by
  obtain ⟨π,hπ⟩ := h
  exact ⟨⟨model large wide z w path,fun _ => rfl,π,
    exactEmpty R B e (row_b large wide z) (row_e large wide z w path),hπ,
    history_counts R B e (row_b large wide z) (row_e large wide z w path) (N := 46)⟩⟩

theorem joint_target_of_prices
    (h : ∀ (l u f : Bool) (v : ℕ → Bool), v 9 = true →
      PriceInput l u f v (Reflect.path v)) : JointTarget :=
  joint_target_of_counts fun l u f v hv => count_of_price l u f v _ (h l u f v hv)

#print axioms joint_target_of_prices
end ForestCert.WordDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
