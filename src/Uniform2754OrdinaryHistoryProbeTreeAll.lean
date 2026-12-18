import Uniform2754OrdinaryHistoryProbeTreePaths
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree
abbrev SetOfPaths := Finset (List Bool)

def words : ℕ → SetOfPaths
  | 0 => {[]}
  | n+1 => extend (words n) (words n)

theorem memWords (n : ℕ) (ys : List Bool) :
    ys ∈ words n ↔ ys.length=n := by
  induction n generalizing ys with
  | zero => simp [words]
  | succ n ih =>
    cases ys with
    | nil => simp [words,extend]
    | cons b ys => simp [words,memExtend,ih]

def sub (b : Bool) (X : SetOfPaths) (n : ℕ) := (words n).filter fun y => b::y ∈ X

theorem subBack (X : SetOfPaths) (n : ℕ) (h : X ⊆ words (n+1)) :
    extend (sub false X n) (sub true X n) = X := by
  ext ys
  cases ys with
  | nil =>
    have e : [] ∉ X := fun p => by have q := (memWords _ _).mp (h p);simp at q
    simp [e,extend,branch]
  | cons b ys =>
    have q : b::ys ∈ X → ys ∈ words n := by
      intro p
      rw [memWords]
      simpa using (memWords _ _).mp (h p)
    cases b <;> simp [memExtend,sub] <;> grind

theorem splitAll {x : Leaves} {n : ℕ} (h : x ∈ all (n+1)) :
    ∃ y ∈ all n,∃ z ∈ all n,x=.node y z := by
  rw [all] at h
  obtain ⟨⟨y,z⟩,m,rfl⟩ := mem_image.mp h
  obtain ⟨i,j⟩ := mem_product.mp m
  exact ⟨y,i,z,j,rfl⟩

theorem existsTree {X : SetOfPaths} {n : ℕ} (h : X ⊆ words n) :
    ∃ x ∈ all n,paths x=X := by
  induction n generalizing X with
  | zero =>
    rcases X.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact ⟨.leaf false,by simp [all],by simp [e,paths]⟩
    have e := h hx
    rw [words,mem_singleton] at e
    subst x
    exact ⟨.leaf true,by simp [all],Subset.antisymm (by simpa [paths] using hx) h⟩
  | succ n ih =>
    obtain ⟨x,hx,e⟩ := ih (X:=sub false X n) (filter_subset _ _)
    obtain ⟨y,hy,f⟩ := ih (X:=sub true X n) (filter_subset _ _)
    refine ⟨.node x y,?_,by rw [paths,e,f,subBack X n h]⟩
    rw [all]
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
#print axioms existsTree
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
