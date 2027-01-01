import HeavySiteAcquire2752
import HeavySiteWitness2752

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
abbrev PairKey := List Arc × List Marker
abbrev Code (X : Type) := (BandSites.Slot × Finset X) ⊕ PairKey

def ordinary (t : BandSites.Slot) (U : Finset X) : Code X := .inl (t,U)
def front (b : PairKey) : Code X := .inr b

structure Book (X : Type) where
  layout : Layout X
  cells : List Arc → ℕ
  footprint : PairKey → Finset X
  choices : Finset PairKey
  edge : X → X → ℚ
  height : BandSites.Slot → ℚ
  nn : ∀ x y, 0 ≤ edge x y
  pos : ∀ t, 0 ≤ height t

namespace Book
variable (B : Book X)

def scheme : Scheme X (Code X) where
  sites := Sum.elim Prod.snd B.footprint
  wt := Sum.elim (fun u => B.layout.coeff u.1 u.2)
    (fun b => coefficient (cellsAt b.1) (B.cells b.1) b.2)
  nn := by
    rintro (⟨t,U⟩|b)
    · exact B.layout.coeff0 t U
    exact nonneg _ _ _

def picks (t : BandSites.Slot) : Finset (Code X) :=
  if t = B.layout.first then B.choices.image front
  else (B.layout.model.Mon t).image (ordinary t)

def root (t : BandSites.Slot) : Root X where
  coeff U := ∑ u ∈ B.picks t with B.scheme.sites u = U, B.scheme.wt u
  edge := B.edge
  a x := if (B.layout.atSite x).role.root = some t then B.layout.donor x else 0
  H := B.height t
  hc _ := sum_nonneg fun u _ => B.scheme.nn u
  hd := B.nn
  ha x := by split <;> first | exact B.layout.donor0 x | exact le_rfl
  hh := B.pos t

def menu (t : BandSites.Slot) : Menu B.scheme := ⟨B.root t,B.picks t,fun _ => rfl⟩

theorem fibre {t : BandSites.Slot} (diff : t ≠ B.layout.first) (U : Finset X) :
    (B.picks t).filter (fun u => B.scheme.sites u = U) =
      if U ∈ B.layout.model.Mon t then {ordinary t U} else ∅ := by
  ext u
  rw [picks,if_neg diff,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨V,hV,rfl⟩,eq⟩
    change V = U at eq
    subst V
    rw [if_pos hV]
    exact mem_singleton_self _
  intro h
  split at h
  · rename_i mem
    rw [mem_singleton] at h
    subst u
    exact ⟨⟨U,mem,rfl⟩,rfl⟩
  exact (notMem_empty _ h).elim

theorem ordinary_coeff {t : BandSites.Slot} (diff : t ≠ B.layout.first) (U : Finset X) :
    (B.root t).coeff U = if U ∈ B.layout.model.Mon t then B.layout.coeff t U else 0 := by
  change (∑ u ∈ B.picks t with B.scheme.sites u = U, B.scheme.wt u) = _
  rw [B.fibre diff]
  split
  · rw [sum_singleton] <;> rfl
  rw [sum_empty]

theorem dominates {t : BandSites.Slot} (diff : t ≠ B.layout.first) :
    Purchase.Dominates B.layout t (B.root t) := by
  intro U nz
  rw [B.ordinary_coeff diff] at nz ⊢
  split at nz
  · rename_i h
    exact ⟨h,by rw [if_pos h]⟩
  exact (nz rfl).elim

theorem on_site (t : BandSites.Slot) (x : X) (h : x ∈ B.layout.model.sitesOf t) :
    (B.root t).a x = B.layout.donor x := by
  have own : (B.layout.atSite x).role.root = some t := (mem_filter.mp h).2
  exact if_pos own

end Book
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.fibre
#print axioms MarkerTerms.Menus.Book.ordinary_coeff
#print axioms MarkerTerms.Menus.Book.dominates
#print axioms MarkerTerms.Menus.Book.on_site
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
