import HeavyDateBlock2752
import HeavyDateTotals2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

attribute [local irreducible] Finset.univ
set_option maxRecDepth 12000

def cumulativeCost (p : Rates) (k : Fin 3) (q j : ℕ) (r : ℚ → ℚ) (e : ℕ) :=
  dot (initial k q) (evaluate r (Compact.blocks p k j e) (terminal (schedule k j p))).2

def compactTicks (V : InputsByDate) : Tariff := fun k q f e =>
  W k q * ∑ j ∈ Ico 26 36, ∑ b : Bool,
    let p := rates (V k q f e j b) k j
    cumulativeCost p k q j up e -
      ((previous (endpoints false f) e).map (cumulativeCost p k q j down)).getD 0

theorem ticks_eq (V : InputsByDate) : ticks (allPlans V) = compactTicks V := by
  funext k q f e
  unfold ticks compactTicks allPlans upperBill difference
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  try dsimp only
  cases previous (endpoints false f) e <;>
    simp [Compact.fold_eq,cumulativeCost]

theorem compact_middle (s : (k : Fin 3) → (q : ℕ) → Source q) (V : InputsByDate)
    (dates : ∀ k q, 29 ≤ q → q ≤ 45 →
      (∑ j ∈ Ico 26 36, prob q (fun a r =>
        deepAt j k q a r ∧ allowed (physical k q) a r)) ≤ terms (s k q) k)
    (contact : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ContactBound (s k (i+1)) V k)
    (budget : Bounds (compactTicks V)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) :=
  middle_of_dates s V dates contact (by rw [ticks_eq]; exact budget)

#print axioms ticks_eq
#print axioms compact_middle
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
