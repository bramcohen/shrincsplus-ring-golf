import HeavyFirstDates2752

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

namespace FirstSource
open Contacts.Sieve Contacts.Sieve.Large Contacts.Sieve.Small FirstCover
open Histories.MarkerTerms

open Menus.Book
variable (P : Price) (V : InputsByDate) (R : GuardRates)

def RequiredBooks (k : Fin 3) (q : ℕ) :=
  let x := extra k q
  ∀ e ∈ endpoints false x, ∀ j, ∀ hj : j ∈ Ico 26 36, ∀ b : Bool, ∀ a r,
    (source P k q).gate j a r → allowed (physical k q) a r →
    (∀ z, MiddleBook.test k z (physicalPath k a r j z) ≤ e) →
    Run.Books k (physicalPath k a r j) (V k q x e j b) (source P k q) j (mem_Ico.mp hj).2
      (demand q) (family b) (length q (P k q e j b)) (R k q x e j b)

theorem as_books (k : Fin 3) (q : ℕ) (books : RequiredBooks P V R k q) :
    DateBooks (source P k q) k V R := by
  intro e he j hj b a r g ok tests
  exact ⟨family b,length q (P k q e j b),demand q,select P k e j b,
    fun xs hs => ((member xs b).mp hs).1,books e he j hj b a r g ok tests⟩

theorem middle
    (books : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 → RequiredBooks P V R k (i+1))
    (budget : Bounds (compactTicks (install V R))) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) :=
  middle_of_books (source P) V R (fun k _ => dates P k) (fun k _ => gates P k)
    (fun k i hi hl hq => as_books P V R k _ (books k i hi hl hq)) budget

#print axioms as_books
#print axioms middle
end FirstSource
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
