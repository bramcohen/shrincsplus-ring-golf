import HeavySiteProduct2752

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
theorem contains (B : Book X) (m : Menu B.scheme)
    (ms : List (Menu B.scheme)) (hm : m ∈ ms) (cs : List (Code X))
    (h : cs ∈ Donor.Codes.choices B.scheme ms) :
    ∃ c ∈ cs, c ∈ m.picks := by
  induction ms generalizing cs with
  | nil => simp at hm
  | cons n ns ih =>
    rw [Donor.Codes.choices] at h
    obtain ⟨⟨c,l⟩,pair,rfl⟩ := mem_image.mp h
    obtain ⟨hc,hl⟩ := mem_product.mp pair
    rcases List.mem_cons.mp hm with rfl|mem
    · exact ⟨c,List.mem_cons_self,hc⟩
    obtain ⟨u,hu,ok⟩ := ih mem l hl
    exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩

namespace Book

variable (B : Book X) (a : Setting) (M : Fin 11 → Words.Mask)
  {q : ℕ} {Y : Type} (T : Finset Y) (u : Y → Term q)
  (seen : Y → Turn → X → Prop)

def allMenus :=
  (left B.layout.first a M).map B.menu ++
    B.menu B.layout.first :: (right B.layout.first a M).map B.menu

theorem recover (cs : List (Code X))
    (ok : cs ∈ Donor.Codes.choices B.scheme (B.allMenus a M).reverse) :
    ∃ b ∈ B.choices, front b ∈ cs ∧
      ∀ i ∈ passing T (fun i => test (u i) (seen i)) cs, key (u i) = b := by
  have mem : B.menu B.layout.first ∈ (B.allMenus a M).reverse := by simp [allMenus]
  obtain ⟨c,hc,hm⟩ := contains B _ _ mem cs ok
  change c ∈ B.picks B.layout.first at hm
  rw [picks,if_pos rfl] at hm
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
  refine ⟨b,hb,hc,fun i hi => ?_⟩
  exact Eq.symm (show b = key (u i) from (mem_filter.mp hi).2 _ hc)

end Book
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.contains
#print axioms MarkerTerms.Menus.Book.recover
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
