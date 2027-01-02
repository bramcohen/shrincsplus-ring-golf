import HeavyDateTerms2752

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

theorem middle_of_dates (s : (k : Fin 3) → (q : ℕ) → Source q) (V : InputsByDate)
    (dates : ∀ k q, 29 ≤ q → q ≤ 45 →
      (∑ j ∈ Ico 26 36, prob q (fun a r =>
        deepAt j k q a r ∧ allowed (physical k q) a r)) ≤ terms (s k q) k)
    (contact : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ContactBound (s k (i+1)) V k)
    (budget : Bounds (ticks (allPlans V))) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) := by
  apply middle_of_change (change_bound budget)
  intro k i hi hl hq
  exact (mul_le_mul_of_nonneg_left (dates k (i+1) hl.1 (by omega)) (W_nonneg _ _)).trans
    (terms_le _ V k (contact k i hi hl hq))

#print axioms middle_of_dates
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
