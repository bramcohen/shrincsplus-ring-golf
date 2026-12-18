import Uniform2754ChainPrefixProofOpenFoldDay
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

def possibleStarts (g : ℕ) := Icc (0:ℤ) (2048-g)
def certifiedSides (g : ℕ) (p : ℚ) (P : ℤ → ℚ) :=
  ∀ y ∈ possibleStarts g, ∃ (S T : Finset Tile) (A B : ℤ → ℤ → ℚ),
    Admits (Walk.front y) S (g-1) y (wholeTile g p) A ∧
    Admits (Walk.back y g) T g (2048-y-g) (wholeTile g p) B ∧
    A (-1) 0 * B (-1) 0 ≤ P y

theorem sharedDays (N : ℕ) (pg : 0 < g)
    {P : ℤ → ℚ} (sidesOK : certifiedSides g p P) :
    ∃ L, (∀ (n : ℕ), n ≤ N → ∀ (k : Fin 3) (j : ℕ), captures k n j g (L.filter (listedBoundary n))) ∧
      (∑ u ∈ L, sectionWeight g p u) ≤ ∑ y ∈ possibleStarts g, P y := by
  have menus (y) (h : y ∈ possibleStarts g) :
      ∃ L, includesDay N g y L ∧ (∑ u ∈ L, sectionWeight g p u) ≤ P y := by
    obtain ⟨S,T,A,B,a,b,c⟩ := sidesOK y h
    obtain ⟨ly,ry⟩ := mem_Icc.mp h
    obtain ⟨L,e,q⟩ := foldDay N pg ly (by omega) a b
    exact ⟨L,e,q.trans c⟩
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
theorem allDays (n : ℕ) (k : Fin 3) (j : ℕ) (pg : 0 < g) (hp : 0 ≤ p)
    {P : ℤ → ℚ} (sidesOK : certifiedSides g p P) :
    ∃ L, captures k n j g L ∧ (∀ u∈L, listedBoundary n u) ∧
      (∑ u ∈ L, sectionWeight g p u) ≤ ∑ y ∈ possibleStarts g, P y := by
  obtain ⟨L,h,f⟩ := sharedDays n pg sidesOK
  exact ⟨_,h n le_rfl k j,fun u hu => (mem_filter.mp hu).2,
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ L) (fun u _ _ => sectionNN hp g u)).trans f⟩
#print axioms sharedDays
#print axioms allDays
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
