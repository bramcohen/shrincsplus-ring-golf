import Uniform2752LargeFirstReadBoardSupport
import Uniform2752LargeFirstReadPickOrigin

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 250000
open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
namespace Board

open Donor

variable {q : ℕ} {P : Plan q}

theorem marker_position (w : Path) (j : ℕ) (y : Bundle P) (en : Enumerated y.1)
    (small : y.2 ∈ Contacts.Sieve.Small.supported (P.len y.1) univ)
    (z : Positions y) :
    ∃ a ≤ 9, atMarker w j y z = atPoint (j+a) (atMarker w j y z).src ∧
      placed w j a (atMarker w j y z).src := by
  obtain ⟨xs,ys⟩ := y
  let i := age xs (List.ofFn ys) z
  let u := coordX xs (List.ofFn ys) z
  have young : i ≤ 8 := by unfold i; cases z <;> simp only [age] <;> omega
  have bound : 0 ≤ u ∧ u ≤ Geometry.size i := by
    unfold u i Geometry.size
    cases z with
    | inl a =>
      have good := (mem_filter.mp (en.valid _ (List.get_mem xs a))).2
      simp only [coordX,age]
      exact ⟨by omega,by exact_mod_cast good⟩
    | inr a =>
      have good := inside_list small _ (List.get_mem (List.ofFn ys) a)
      unfold Contacts.Sieve.Small.inside at good
      simp only [coordX,age]
      exact ⟨by omega,by exact_mod_cast good.2.le⟩
  let v : Site := ⟨absolute (frame w j) i (1024+u),absolute_lt _ _ _⟩
  have mark : (frame w j).atSite i v (1024+u) := (absolute_eq _ _ _ _).mpr rfl
  refine ⟨i+1,by omega,?_,placed_first w j i v u bound.1 bound.2 mark⟩
  rw [show j+(i+1) = j+1+i by omega]
  rfl

#print axioms marker_position
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
