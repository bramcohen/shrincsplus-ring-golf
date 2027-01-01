import Uniform2752LargeFirstReadRouteOrder
import Uniform2752LargeFirstReadSieveAll
import Uniform2752InteriorBandTriples

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

namespace Column

def innerSites (S : Finset Arc) := S.filter interior

def routeMenu (D : Finset (List Arc)) : Menu where
  sets := D.image List.toFinset
  count S := (innerSites S).card
  arc S j := (Reentry.LargePort.Donor.headOrder (innerSites S) j).val
  inj S _ := Subtype.val_injective.comp (Reentry.LargePort.Donor.headOrder (innerSites S)).injective
  member S _ j := (mem_filter.mp (Reentry.LargePort.Donor.headOrder (innerSites S) j).property).1
  inside S _ j := (mem_filter.mp (Reentry.LargePort.Donor.headOrder (innerSites S) j).property).2

theorem enumerated_valid {xs : List Arc} (en : Enumerated xs) : Profile.Valid xs.toFinset :=
  ⟨en.minimal,fun _ h => en.valid _ (List.mem_toFinset.mp h),en.zero⟩

theorem skip_triples {xs : List Arc} (en : Enumerated xs) (skip : xs ∉ triples) :
    ¬ (xs.toFinset.card = 3 ∧ (missing xs.toFinset).card = 0) := by
  rintro ⟨size,zero⟩
  apply skip
  rw [List.toFinset_card_of_nodup en.distinct] at size
  refine (triple_iff en).mpr ⟨size,fun n hn => ?_⟩
  by_contra miss
  have mem : n ∈ missing xs.toFinset := mem_sdiff.mpr ⟨hn,miss⟩
  rw [card_eq_zero.mp zero] at mem
  exact notMem_empty _ mem

theorem route_listed {q : ℕ} {D : Finset (List Arc)} {r col : ℕ}
    (en : ∀ xs ∈ D, Enumerated xs)
    (skip : ∀ xs ∈ D, xs ∉ triples)
    (live : ∀ xs ∈ D, xs.length + (firstPlan q r).len xs ≤ q)
    (column : ∀ xs ∈ D, Profile.col xs.toFinset = col) :
    Listed q (routeMenu D) r col ordered := by
  have get (S : Finset Arc) (hs : S ∈ (routeMenu D).sets) : ordered S ∈ D := by
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
    rwa [(en _ hx).canonical]
  refine ⟨⟨?_,?_,?_⟩,fun _ _ => ordered_set _,fun S hs => (en _ (get _ hs)).distinct,
    fun S hs => live _ (get _ hs),?_⟩
  · intro S hs
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
    exact enumerated_valid (en _ hx)
  · intro S hs
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
    refine le_min ?_ (valid_card_le_33 (enumerated_valid (en _ hx)))
    rw [List.toFinset_card_of_nodup (en _ hx).distinct]
    exact (Nat.le_add_right _ _).trans (live _ hx)
  · intro S hs
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
    exact skip_triples (en _ hx) (skip _ hx)
  intro S hs
  obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
  exact column _ hx

#print axioms route_listed
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
