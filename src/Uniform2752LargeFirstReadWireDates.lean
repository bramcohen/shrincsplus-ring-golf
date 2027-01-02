import Uniform2752LargeFirstReadWireReserve
import Uniform2752LargeFirstReadRouteThreeLists
import Uniform2752InteriorBandTripleCaps
import Uniform2752LargeFirstHorizon

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Large Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariff
namespace Board

theorem small_triple {xs : List Arc} (tri : xs ∈ triples) {x : Arc} (mem : x ∈ xs) :
    x.1.val ≤ 1 := by
  have early : ∀ a ∈ Direct.early, a.1.val ≤ 1 := by decide +kernel
  exact early x (Direct.triple_sub _ tri (List.mem_toFinset.mpr mem))

theorem marker_range (w : Path) (j R : ℕ) (D : Finset (List Arc)) (d : ℕ) (b : Bool)
    (branch : ∀ xs ∈ D, xs ∈ triples ↔ b = true)
    (z : Markers (bundles (firstPlan 29 R) D d)) :
    j < (marked w j z).start ∧ (marked w j z).start ≤ j + (if b then 2 else 9) := by
  obtain ⟨⟨⟨xs,ys⟩,hy⟩,i⟩ := z
  change j < j+1+Contacts.Sieve.Small.age xs (List.ofFn ys) i ∧
    j+1+Contacts.Sieve.Small.age xs (List.ofFn ys) i ≤ _
  refine ⟨by omega,?_⟩
  cases b
  · cases i <;> simp only [Contacts.Sieve.Small.age,Bool.false_eq_true,if_false] <;> omega
  have tri : xs ∈ triples := (branch xs (mem_filter.mp (mem_sigma.mp hy).1).1).mpr rfl
  cases i with
  | inl a =>
    have := small_triple tri (List.get_mem xs a)
    simp only [Contacts.Sieve.Small.age,if_true]
    omega
  | inr a =>
    have eq : (firstPlan 29 R).len xs = 0 := Ref.Column.triple_len _ tri
    have bad := a.isLt
    simp only [List.length_ofFn,eq] at bad
    omega

theorem paid_range (w : Path) (j : ℕ) (M : Fin 11 → Miss) (c : Change) (T : ℕ → Terms)
    (i : Keys (pool w (paidDates j M c) j T)) : i.val.1 ≤ 45 := by
  obtain ⟨s,_,hs⟩ := mem_biUnion.mp i.property
  obtain ⟨m,hm,hy⟩ := mem_biUnion.mp hs
  have live : s.val < 44 := mem_range.mp (mem_filter.mp (mem_filter.mp s.property).1).1
  exact (pick_date live hm hy).1

#print axioms small_triple
#print axioms marker_range
#print axioms paid_range
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
