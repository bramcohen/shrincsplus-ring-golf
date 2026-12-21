import Uniform2754OrderedClip
import Uniform2754HighEndpointLink
import Uniform2754OrderedClassLimit

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

abbrev Row := ℕ × ℕ × ℕ
abbrev Selector := Fin 3 → ℕ → ℕ → Fin 9 → Prop
abbrev Omission := Fin 3 → (n : ℕ) → ℕ → Fin 9 → Ticket → Bucket n → Prop

def width (x : Row) : Fin 3 := ⟨x.2.1 % 3, Nat.mod_lt _ (by decide)⟩

def rows (proj : Selector) (x : Row) : Finset (ℕ × Fin 9) :=
  let days := if x.1 = 0 then Ico 26 32 else Ico 32 36
  (days ×ˢ univ).filter fun z =>
    Link.Cell (width x) (x.2.2-1) z.1 z.2 ∧ ¬ proj (width x) x.2.2 z.1 z.2

def bill (proj : Selector) (x : Row) (cost : Fin 3 → ℕ → ℕ → Fin 9 → ℚ) :=
  ∑ z ∈ rows proj x, Link.cellWeight (width x) (x.2.2-1) z.1 *
    cost (width x) x.2.2 z.1 z.2 * 2^20

def physical (k : Fin 3) (n j : ℕ) (m : Fin 9) := clipCost k n j m (cuts j)
def skipped (dropped : Omission) (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  skipCost k n j m (cuts j) (dropped k n j m)
def exceptions (dropped : Omission) (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  debit k n j m (cuts j) (dropped k n j m)

def ticks (x : Row) (i : ℕ) : ℚ := EndTable.reserveTicks x.1 x.2.1 x.2.2 i

variable (proj : Selector) (dropped : Omission)

def PhysicalBound : Prop :=
  ∀ x ∈ EndTable.reserveCells, bill proj x physical ≤ ticks x 0

def SkipBound : Prop :=
  ∀ x ∈ EndTable.reserveCells, bill proj x (skipped dropped) ≤ ticks x 1

theorem splitBill (x : Row) : bill proj x (exceptions dropped) =
    bill proj x physical + bill proj x (skipped dropped) := by
  unfold bill
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold exceptions physical skipped
  rw [debit_eq,mul_add,add_mul]

theorem total (hp : PhysicalBound proj) (hs : SkipBound proj dropped) :
    ∑ x ∈ EndTable.reserveCells, (bill proj x (exceptions dropped) + ticks x 2) ≤
      (1886773 : ℚ) := by
  have h : (∑ x ∈ EndTable.reserveCells, ∑ i ∈ range 3, ticks x i) = (1886773 : ℚ) := by
    unfold ticks
    exact_mod_cast EndTable.reserveTotal
  rw [← h]
  apply sum_le_sum
  intro x hx
  rw [splitBill]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  exact add_le_add (add_le_add (hp x hx) (hs x hx)) le_rfl

#print axioms splitBill
#print axioms total
variable (fallback : Fin 3 → ℕ → ℕ → ℕ → ℚ)

def RetainedBound : Prop :=
  ∀ (k : Fin 3) (n j : ℕ) (m : Fin 9), Link.Cell k (n-1) j m → ¬ proj k n j m →
    Reviewed k n j m (dropped k n j m) (OrderedClass.limit fallback k j m.val (n-1))

def ShortMenu : Prop :=
  ∀ (k : Fin 3) (n j : ℕ) (m : Fin 9), Link.Cell k (n-1) j m → ¬ proj k n j m → m.val < 8

def retainedTicks (proj : Selector) (x : Row) : ℚ :=
  ∑ z ∈ rows proj x, (EndTable.endTicks (width x).val x.2.2 z.1 z.2.val : ℚ)

theorem reduced (k : Fin 3) (n j : ℕ) (m : Fin 9)
    (hc : Link.Cell k (n-1) j m) (ho : ¬ proj k n j m)
    (hm : ShortMenu proj) (hr : RetainedBound proj dropped fallback) :
    Link.cellWeight k (n-1) j * (Link.physCost k n j m - exceptions dropped k n j m) ≤
      Link.cellWeight k (n-1) j * (Load.unitCap k * OrderedClass.limit fallback k j m.val (n-1)) := by
  have hw : 0 ≤ Link.cellWeight k (n-1) j := by
    unfold Link.cellWeight
    split <;> exact weightBy_nonneg _ _ _
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
    (clippedPiece k n j m (cuts j) (dropped k n j m) (hm k n j m hc ho)
      _ (hr k n j m hc ho))) hw

theorem perCell (k : Fin 3) (n j : ℕ) (m : Fin 9) (hn : 1 ≤ n)
    (hc : Link.Cell k (n-1) j m) (ho : ¬ proj k n j m)
    (hm : ShortMenu proj) (hr : RetainedBound proj dropped fallback) :
    Link.cellWeight k (n-1) j * Link.physCost k n j m * 2^20 ≤
      (EndTable.endTicks k.val n j m.val : ℚ) +
      Link.cellWeight k (n-1) j * exceptions dropped k n j m * 2^20 := by
  have hw : 0 ≤ Link.cellWeight k (n-1) j := by
    unfold Link.cellWeight
    split <;> exact weightBy_nonneg _ _ _
  have hp := clippedPiece k n j m (cuts j) (dropped k n j m) (hm k n j m hc ho)
    _ (hr k n j m hc ho)
  have a := OrderedClass.cross fallback k j m.val (n-1) (n-1) m rfl hc hc rfl
  rw [Nat.sub_add_cancel hn] at a
  have b : ((EndTable.endTicks k.val n j m.val - 1 : ℕ) : ℚ) ≤
      (EndTable.endTicks k.val n j m.val : ℚ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have t : (0:ℚ) ≤ EndTable.endTicks k.val n j m.val := Nat.cast_nonneg _
  unfold exceptions
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hw)
    (show (0:ℚ) ≤ 2^20 by norm_num)) ?_
  rw [mul_add,add_mul]
  refine add_le_add ?_ le_rfl
  linarith only [a,b,t]

theorem aggregate (hm : ShortMenu proj) (hr : RetainedBound proj dropped fallback)
    (hp : PhysicalBound proj) (hs : SkipBound proj dropped) :
    (∑ x ∈ EndTable.reserveCells, (bill proj x Link.physCost + ticks x 2)) ≤
      (∑ x ∈ EndTable.reserveCells, retainedTicks proj x) + 1886773 := by
  refine le_trans ?_ (add_le_add le_rfl (total proj dropped hp hs))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  unfold EndTable.reserveCells at hx
  have lo : 29 ≤ x.2.2 := (mem_Icc.mp (mem_product.mp (mem_product.mp hx).2).2).1
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  unfold bill retainedTicks
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  unfold rows at hz
  have h := (mem_filter.mp hz).2
  exact perCell proj dropped fallback _ _ _ _ (by omega) h.1 h.2 hm hr

#print axioms reduced
#print axioms perCell
#print axioms aggregate
end
end Uniform2754.PriceBridge.OrderedReserve
