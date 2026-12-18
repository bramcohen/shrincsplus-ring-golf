import Uniform2754ChainRepairGapTrailMerge
import Uniform2754ChainRepairGapLoadRoute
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


namespace Forest.Walk
variable {i : Fin 63} {j : ℕ} {J : Type} [DecidableEq J] (F : Roster n k j i J)
variable {D o x R C : ℚ} {V : ℕ → ℚ}

def Daily (D o x : ℚ) (V : ℕ → ℚ) (P : ℤ → ℚ) :=
  ∀ y∈starts i,∃ (S T : Finset Tile) (A B : ℤ → ℤ → ℚ),
    Admits (front y) S i.val y (fee F D o x V y) A ∧
    Admits (back y (i.val+1)) T (i.val+1) (2048-y-(i.val+1)) (fee F D o x V y) B ∧
    base F D o x V * A (-1) 0 * B (-1) 0 ≤ P y

theorem fold (P : ℤ → ℚ) (nb : 0 ≤ base F D o x V) (proof : Daily F D o x V P) :
    ∃ U : Finset Layout,Exhaustive n i U ∧ cost F U D o x V ≤ ∑ y∈starts i,P y := by
  have r (y) (m : y∈starts i) : ∃ U : Finset Layout,SingleDay i y U n ∧
      (∑ z∈U,spanPrice F D o x V z) ≤ P y := by
    obtain ⟨S,T,A,B,l,h,v⟩ := proof _ m
    obtain ⟨U,a,q⟩ := foldAt F m nb l h
    exact ⟨U,a,q.trans v⟩
  choose! U spec le using r
  refine ⟨(starts i).biUnion U,?_,?_⟩
  · intro y m xs ys l h a
    exact mem_biUnion.mpr ⟨y,m,(spec y m).2 xs ys l h a⟩
  have dis : Set.PairwiseDisjoint (starts i:Set ℤ) U := by
    intro y my z mz ne
    exact disjoint_left.mpr fun a u v => ne (((spec y my).1 a u).symm.trans ((spec z mz).1 a v))
  rw [cost,sum_biUnion dis]
  exact sum_le_sum le

theorem ticket (P : ℤ → ℚ) (nb : 0 ≤ base F D o x V) (proof : Daily F D o x V P)
    (r : 0 ≤ R) (h : ℕ) (a : 0 ≤ x) (nz : 0 < x^h)
    (bill : R*(∑ y∈starts i,P y)/x^h ≤ C) :
    ∃ (T : Finset Layout) (z : ℚ),Exhaustive n i T ∧ 0 ≤ z ∧ 0 < z^h ∧
      R*cost F T D o z V/z^h ≤ C := by
  obtain ⟨T,e,v⟩ := fold F P nb proof
  exact ⟨T,x,e,a,nz,(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v r) nz.le).trans bill⟩
#print axioms ticket
end Forest.Walk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

