import Alias29ColumnWire
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Short2755.Primary.RootGame.Alias29.External.Experiment
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 950000
set_option exponentiation.threshold 10000
noncomputable section

abbrev Payload := Fin 8 × Fin 4096 × Fin 12 × Node × Node
def fillSite (w : Payload) : Site := ⟨w.1.val+1,w.2.1.val,w.2.2.1.val,w.2.2.2.1,w.2.2.2.2⟩
def siteBook : Finset Query := Finset.univ.image (Site.query ∘ fillSite)
theorem siteBook_mem (q : Query) : q ∈ siteBook ↔ ∃ w, (fillSite w).query = q := by
  simp only [siteBook,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
attribute [local irreducible] siteBook

theorem Site.inside {x : Site} (h : x.ok) : x.query ∈ siteBook := by
  rcases x with ⟨k,i,n,a,b⟩
  simp only [ok] at h
  rw [siteBook_mem]
  refine ⟨(⟨k-1,by omega⟩,⟨i,h.2.2.1⟩,⟨n,h.2.2.2⟩,a,b),?_⟩
  simp only [fillSite,Nat.sub_add_cancel h.1]

theorem book_of_mem {q : Query} (h : q ∈ siteBook) : ∃ x : Site, x.ok ∧ x.query = q := by
  obtain ⟨w,eq⟩ := (siteBook_mem q).mp h
  refine ⟨fillSite w,?_,eq⟩
  simp only [Site.ok,fillSite]
  omega

theorem merge_out (p : BitVec 128 × BitVec 128) : Pk.merge p ∉ siteBook := by
  intro e
  obtain ⟨x,h,eq⟩ := book_of_mem e
  exact Site.merge_ne h p eq

theorem repeat_out (j : Nat) (a : Ans) : Pk.repeatQ j a ∉ siteBook := by
  intro e
  obtain ⟨x,h,eq⟩ := book_of_mem e
  exact Site.repeat_ne h j a eq

variable {D : Finset Query} (inc : siteBook ⊆ D)
theorem addressOK (v : Leaves) (j : TopSites) : (below v (tr 3) 9 0 j).ok :=
  ((below_ok v (tr 3) 9 0 (by decide) fits3).2 j).1.1

def wireAddress (inc : siteBook ⊆ D) (v : Leaves) : TopSites ↪ D where
  toFun j := ⟨(below v (tr 3) 9 0 j).query,inc (Site.inside (addressOK v j))⟩
  inj' := by
    intro i j h
    exact (below_ok v (tr 3) 9 0 (by decide) fits3).1
      (Site.inj (addressOK v i) (addressOK v j) (congrArg Subtype.val h))

structure Lower (D : Finset Query) where
  leaves : (D → Ans) → Leaves
  stable : ∀ x y, (∀ d : D, d.val ∉ siteBook → y d = x d) → leaves y = leaves x

def physical (inc : siteBook ⊆ D) (v : Lower D) : Placement D TopSites where
  pick t := wireAddress inc (v.leaves t)
  fixed x y h := by
    refine congrArg (wireAddress inc) (v.stable x y ?_)
    intro d hd
    apply h
    intro j e
    apply hd
    rw [← e]
    exact Site.inside (addressOK _ j)

theorem actualShortage (v : Lower D) (inc : siteBook ⊆ D) :
    ShrincsGolfCandidate.CodeW.umean (D → Ans) (price (physical inc v)) ≤ (1:ℚ)/2^132 :=
  transfer _
#print axioms actualShortage
#print axioms repeat_out
#print axioms merge_out
end
end Alias29.Shortage
