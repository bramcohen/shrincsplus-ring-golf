import Uniform2754ChainPrefixProofOpenSides
import Uniform2754ChainPrefixProofOpenCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
theorem forwardDays (N : ℕ) (pg : 0 < g)
    {S T : Finset Tile} {A B : ℤ → ℤ → ℚ}
    (left : Forward Forest.sides S (g-1) 2047 (wholeTile g p) A)
    (right : Forward (Forest.sides.flip 2048) T g 2047 (wholeTile g p) B) :
    ∃ L, (∀ (n : ℕ), n ≤ N → ∀ (k : Fin 3) (j : ℕ), captures k n j g (L.filter (listedBoundary n))) ∧
      (∑ u ∈ L, sectionWeight g p u) ≤ ∑ y ∈ possibleStarts g, productSide g A B y := by
  have menus (y) (h : y ∈ possibleStarts g) :
      ∃ L, includesDay N g y L ∧ (∑ u ∈ L, sectionWeight g p u) ≤ productSide g A B y := by
    obtain ⟨ly,ry⟩ := mem_Icc.mp h
    exact pairMenu pg ly (by omega) left right N
  choose! U spec le using menus
  let L := (possibleStarts g).biUnion U
  refine ⟨L,?_,?_⟩
  · intro n hn k j x b y xs ys e m reg legalLaw
    have hs : y ∈ possibleStarts g := mem_Icc.mpr ⟨e.start,by have h := e.bound;omega⟩
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hs,?_⟩,⟨y,xs,ys,reg,rfl⟩⟩
    have w := unlabel e
    have a := (spec y hs).2 _ _ w.1 w.2 (by simp only [List.length_map];omega) (GapEdges.seen (xs++ys)) (by
      rw [← List.map_append];exact legalLaw.1)
    simpa only [Boundary.read,List.map_append,List.length_map] using a
  have dis : Set.PairwiseDisjoint (possibleStarts g : Set ℤ) U := by
    intro y my z mz ne
    exact disjoint_left.mpr fun a u v => ne (((spec y my).1 a u).symm.trans ((spec z mz).1 a v))
  unfold L
  rw [sum_biUnion dis]
  exact sum_le_sum le
theorem forwardCharge {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (w charge : I → ℚ)
    (pg : 0 < g) {S T : Finset Tile} {A B : ℤ → ℤ → ℚ}
    (left : Forward Forest.sides S (g-1) 2047 (wholeTile g (1/134)) A)
    (right : Forward (Forest.sides.flip 2048) T g 2047 (wholeTile g (1/134)) B)
    {C : ℚ} (hc : 0 ≤ C)
    (env : ∀ d, gapShifted g d (fun t => ∑ i ∈ s, w i * V i t) * 134^d ≤ C)
    (bound : ∀ L : Finset Boundary, (∀ (n : ℕ), n ≤ 28 → ∀ k j,
        captures k n j g (L.filter (listedBoundary n))) →
      ∀ i ∈ s, charge i ≤ w i * ∑ u ∈ L, gapAmount g (V i) u) :
    (∑ i ∈ s, charge i) ≤ C * ∑ y ∈ possibleStarts g, productSide g A B y := by
  obtain ⟨L,hL,bill⟩ := forwardDays 28 pg left right
  exact (sum_le_sum (bound L hL)).trans (bulkSections s V w L g hc env bill)
#print axioms forwardDays
#print axioms forwardCharge
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
