import HeavyColumnRoute2752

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

abbrev GuardRates := Fin 3 → ℕ → Bool → ℕ → ℕ → Bool → Bool → ℕ

def install (V : InputsByDate) (R : GuardRates) : InputsByDate :=
  fun k q f e j b => GuardPower.attach (V k q f e j b) (R k q f e j b)

def Positions {q : ℕ} (s : Source q) (k : Fin 3) (V : InputsByDate) (R : GuardRates) :=
  let x := extra k q
  ∀ e ∈ endpoints false x, ∀ j ∈ Ico 26 36, ∀ b, ∀ a r,
    s.gate j a r → allowed (physical k q) a r →
      (∀ z, MiddleBook.test k z (physicalPath k a r j z) ≤ e) →
    Nonempty (Position s k j e b (physicalPath k a r j) (V k q x e j b) (R k q x e j b))

theorem contact_of_positions {q : ℕ} (s : Source q) (k : Fin 3)
    (V : InputsByDate) (R : GuardRates)
    (gate : ∀ j ∈ Ico 26 36, ∀ a r, s.gate j a r → Event.regular k a r)
    (pos : Positions s k V R) : ContactBound s (install V R) k := by
  intro e he j hj b a r g ok tests
  obtain ⟨p⟩ := pos e he j hj b a r g ok tests
  exact position_route s k j e b _ _ (gate j hj) a r p

theorem middle_positions (s : (k : Fin 3) → (q : ℕ) → Source q)
    (V : InputsByDate) (R : GuardRates)
    (dates : ∀ k q, 29 ≤ q → q ≤ 45 →
      (∑ j ∈ Ico 26 36, prob q (fun a r =>
        deepAt j k q a r ∧ allowed (physical k q) a r)) ≤ terms (s k q) k)
    (gate : ∀ k q, ∀ j ∈ Ico 26 36, ∀ a r, (s k q).gate j a r → Event.regular k a r)
    (pos : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 → Positions (s k (i+1)) k V R)
    (budget : Bounds (compactTicks (install V R))) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) :=
  compact_middle s (install V R) dates
    (fun k i hi hl hq => contact_of_positions _ _ V R (gate k _) (pos k i hi hl hq)) budget

#print axioms contact_of_positions
#print axioms middle_positions
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
