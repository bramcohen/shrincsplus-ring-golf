import HeavyHeadScale2752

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

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

namespace Bundle
variable {B f} {J : Finset X} (t : B.Bundle f J x)
theorem located {u : BandSites.Site} {z : Arc} (showing : f.Shows u z)
    (inside : Large.interior z) :
    f.Located (View.liftAge (Large.age z)) u z.2.val := by
  have eq : View.liftAge (Large.age z) = (⟨z.1.val,by omega⟩ : Fin 9) := by
    apply Fin.ext
    have := inside.1
    simp only [View.liftAge,Large.age]
    omega
  rw [eq]
  refine ⟨showing.1,?_,showing.2⟩
  change 0 < (z.2.val : ℤ) ∧ (z.2.val : ℤ) < (2:ℤ)^z.1.val
  exact_mod_cast inside.2

theorem small_set (U : Finset X) :
    (U \ Contacts.Sieve.Family.directSet J x) ∩ Jᶜ = U \ J := by
  ext i
  simp only [mem_inter,mem_sdiff,mem_compl,Contacts.Sieve.Family.directSet,mem_filter]
  tauto

def assemble (R : ℚ) : B.Family f R (extra J x) (Contacts.Sieve.Family.directSet J x) Jᶜ where
  menu := t.menu
  group := t.group R
  key := t.key
  cover := t.cover
  large := by
    constructor
    intro S hs
    refine ⟨t.enum S,fun j => ?_⟩
    exact located (t.showsSite S hs _ (mem_sdiff.mp (t.enum S j).property).1)
      (t.interior_site S hs j)
  fixed := by
    intro S hs p hp
    change (B.footprint (t.key S p) \ Contacts.Sieve.Family.directSet J x) \ Jᶜ =
      t.fixed S \ Contacts.Sieve.Family.directSet J x
    have eq : B.footprint (t.key S p) ∩ J = t.fixed S := t.common S hs p hp
    rw [← eq]
    ext i
    simp only [mem_sdiff,mem_compl,mem_inter]
    tauto
  small S _ p _ := small_set (J := J) (x := x) (B.footprint (t.key S p))
  charge S hs p hp := (t.charge R S hs p hp).le
  placed := by
    intro S hs p hp
    obtain ⟨v,hv⟩ := t.small S hs p hp
    refine ⟨v.symm.toEmbedding,fun j => ?_⟩
    have h := hv (v.symm j)
    rw [v.apply_symm_apply] at h
    exact h
end Bundle

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Bundle.located
#print axioms MarkerTerms.Menus.Book.Bundle.small_set
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
