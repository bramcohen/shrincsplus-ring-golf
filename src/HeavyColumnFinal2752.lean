import HeavyColumnBudget2752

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
set_option maxRecDepth 18000

def PositionBounds {q : ℕ} (s : Source q) (k : Fin 3) (V : InputsByDate) (R : GuardRates) :=
  let x := extra k q
  ∀ e ∈ endpoints false x, ∀ j ∈ Ico 26 36, ∀ b, ∀ a r,
    s.gate j a r → allowed (physical k q) a r →
      (∀ z, MiddleBook.test k z (physicalPath k a r j z) ≤ e) →
    CostBound s k j e b (physicalPath k a r j) (V k q x e j b) (R k q x e j b)

theorem middle_of_envelopes (s : (k : Fin 3) → (q : ℕ) → Source q)
    (V : InputsByDate) (R : GuardRates)
    (dates : ∀ k q, 29 ≤ q → q ≤ 45 →
      (∑ j ∈ Ico 26 36, prob q (fun a r =>
        deepAt j k q a r ∧ allowed (physical k q) a r)) ≤ terms (s k q) k)
    (gate : ∀ k q, ∀ j ∈ Ico 26 36, ∀ a r, (s k q).gate j a r → Event.regular k a r)
    (pos : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 → PositionBounds (s k (i+1)) k V R)
    (budget : Bounds (compactTicks (install V R))) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) := by
  refine middle_positions s V R dates gate ?_ budget
  intro k i hi hl hq
  dsimp only [Positions]
  intro e he j hj b a r g ok tests
  exact position_of_cost _ _ _ _ _ _ _ _ (pos k i hi hl hq e he j hj b a r g ok tests)

#print axioms middle_of_envelopes
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
