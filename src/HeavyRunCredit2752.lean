import HeavyRunPrices2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Target.Owners
namespace Register
variable {Y : Type} {q n : ℕ} (J : Finset Y) (names : Y → Fin n → Fin q)
variable (I : Uniform2752InteriorBandRates.Inputs) (D : X → ℕ) (A R : Finset X)
  (v : Fin n ≃ ↥(A ∪ R))
open NearArc
variable (mark : Option (Fin n))

def allowance (w : Fin n) :=
  nearCap I.triple (decide ((site B A R v w).role = .guard))
    ((site B A R v w).role.date-I.j) / 2048

def credit (w : Fin n) (p : Y) (i : Fin q) :=
  if ∃ r, mark = some r ∧ r < w ∧ names p r = i then allowance B I A R v w else 0

theorem allowance_nn (w : Fin n) : 0 ≤ allowance B I A R v w :=
  div_nonneg (cap_nn _ _ _) (by norm_num)

theorem credit_nn (w : Fin n) (p : Y) (i : Fin q) :
    0 ≤ credit B names I A R v mark w p i := by
  unfold credit
  split
  · exact allowance_nn _ _ _ _ _ _
  exact le_rfl

theorem credit_local : Local J names (credit B names I A R v mark) := by
  intro w p hp a ha pre
  funext i
  have eq : (∃ r, mark = some r ∧ r < w ∧ names p r = i) ↔
      ∃ r, mark = some r ∧ r < w ∧ names a r = i := by
    apply exists_congr
    intro r
    by_cases h : r < w
    · rw [Log.earlier_eq pre h]
    simp [h]
  simp only [credit,eq]

theorem credit_sum (w : Fin n) (p : Y) :
    ∑ i, credit B names I A R v mark w p i ≤ allowance B I A R v w := by
  have nn := allowance_nn B I A R v w
  cases mark with
  | none => simpa [credit] using nn
  | some r =>
    rw [sum_eq_single_of_mem (names p r) (mem_univ _)]
    · unfold credit
      split <;> first | exact le_rfl | exact nn
    intro i _ ne
    simp [credit,Ne.symm ne]

end Register

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Register.allowance_nn
#print axioms MarkerTerms.Menus.Book.Register.credit_nn
#print axioms MarkerTerms.Menus.Book.Register.credit_local
#print axioms MarkerTerms.Menus.Book.Register.credit_sum
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
