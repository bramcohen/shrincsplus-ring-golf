import HeavyHeadPickCharge2752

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

open Histories Histories.MarkerTerms Histories.MarkerTerms.Menus.Book
open Contacts.Sieve.Large

def DateBooks {q : ℕ} (s : Source q) (k : Fin 3) (V : InputsByDate) (R : GuardRates) :=
  let x := extra k q
  ∀ e ∈ endpoints false x, ∀ j, ∀ hj : j ∈ Ico 26 36, ∀ b, ∀ a r,
    s.gate j a r → allowed (physical k q) a r →
    (∀ z, MiddleBook.test k z (physicalPath k a r j z) ≤ e) →
    ∃ D n c, Selected s k j e b D n c ∧ (∀ xs ∈ D, Enumerated xs) ∧
      Run.Books k (physicalPath k a r j) (V k q x e j b) s j (mem_Ico.mp hj).2 c D n
        (R k q x e j b)

def Gates {q : ℕ} (s : Source q) (k : Fin 3) :=
  ∀ j ∈ Ico 26 36, ∀ a r, s.gate j a r →
    (Event.regular k a r ∧ Paid.prior k j a r) ∧ Meeting.blocked k a r j

theorem position_books {q : ℕ} (s : Source q) (k : Fin 3) (V : InputsByDate) (R : GuardRates)
    (gate : Gates s k) (books : DateBooks s k V R) : PositionBounds s k V R := by
  intro e he j hj b a r g ok tests
  obtain ⟨D,n,c,selected,enum,ready⟩ := books e he j hj b a r g ok tests
  exact Run.cost_from_books k (physicalPath k a r j) (V k q (extra k q) e j b) s
    j (mem_Ico.mp hj).2 c D n (fun u w hg => (gate j hj u w hg).1)
    (fun u w hg => (gate j hj u w hg).2) (R k q (extra k q) e j b) e b selected enum ready

theorem middle_of_books (s : (k : Fin 3) → (q : ℕ) → Source q)
    (V : InputsByDate) (R : GuardRates)
    (dates : ∀ k q, 29 ≤ q → q ≤ 45 →
      (∑ j ∈ Ico 26 36, prob q (fun a r =>
        deepAt j k q a r ∧ allowed (physical k q) a r)) ≤ WordTariff.terms (s k q) k)
    (gate : ∀ k q, Gates (s k q) k)
    (pos : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 → DateBooks (s k (i+1)) k V R)
    (budget : Bounds (compactTicks (install V R))) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) := by
  exact middle_of_envelopes s V R dates (fun k q j hj a r g => (gate k q j hj a r g).1.1)
    (fun k i hi hl hq => position_books _ _ _ _ (gate k _) (pos k i hi hl hq)) budget

#print axioms position_books
#print axioms middle_of_books
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
