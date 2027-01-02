import HeavySlotRank2752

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

namespace Sequence

variable (D : X → ℕ) (U : Finset X) {n : ℕ} (e : Fin n ≃ ↥U)

structure Ordered : Prop where
  dates : Monotone fun i => (B.layout.atSite (e i).val).role.date
  tie : ∀ i j, i ≤ j →
    (B.layout.atSite (e i).val).role.date = (B.layout.atSite (e j).val).role.date →
    D (e i).val ≤ D (e j).val

theorem order (q : ℕ) (cut : ∀ x, D x ≤ q) :
    ∃ g : Fin U.card ≃ ↥U, Ordered B D U g := by
  let date := fun x => (B.layout.atSite x).role.date
  obtain ⟨g,hg⟩ := sorted U (fun x => date x * (q+1) + D x)
  refine ⟨g,?_,?_⟩
  · intro i j le
    exact le_of_not_gt fun lt => (hg le).not_gt (pack_lt lt (Nat.lt_succ_of_le (cut _)))
  intro i j le day
  have h := hg le
  change date (g i).val * (q+1) + D (g i).val ≤ date (g j).val * (q+1) + D (g j).val at h
  change date (g i).val = date (g j).val at day
  rw [day] at h
  exact Nat.le_of_add_le_add_left h

theorem draws {m : ℕ} (day : Fin m → ℕ) :
    ∃ rank : Fin m ≃ Fin m, Monotone fun i => day (rank.symm i) := by
  obtain ⟨e,he⟩ := sorted (univ : Finset (Fin m)) day
  let cast := finCongr (show m = (univ : Finset (Fin m)).card by simp)
  let forget : ↥(univ : Finset (Fin m)) ≃ Fin m :=
    ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  let g := (cast.trans e).trans forget
  refine ⟨g.symm,?_⟩
  intro i j le
  exact he (show cast i ≤ cast j from le)

end Sequence

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Sequence.order
#print axioms MarkerTerms.Menus.Book.Sequence.draws
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
