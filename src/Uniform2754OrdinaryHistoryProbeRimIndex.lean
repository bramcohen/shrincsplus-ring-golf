import Uniform2754OrdinaryHistoryProbeRimUsage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

theorem makeIndex (n j : ℕ) (lo : 0 < j) (hi : j < 2^n) :
    ∃ e : Boundary,layer e=n ∧ Seam.Tree.index e=j := by
  induction n generalizing j with
  | zero => simp at hi;omega
  | succ n ih =>
    rw [pow_succ] at hi
    rcases lt_trichotomy j (2^n) with h|h|h
    · obtain ⟨e,l,i⟩ := ih j lo h
      exact ⟨.inside false e,by simp [layer,l],by simp [Seam.Tree.index,i]⟩
    · exact ⟨.joint n,rfl,h.symm⟩
    obtain ⟨e,l,i⟩ := ih (j-2^n) (by omega) (by omega)
    exact ⟨.inside true e,by simp [layer,l],by simp [Seam.Tree.index,i,l];omega⟩

theorem splitMark (x : Site) (h : j ≤ 2^(n+1)) :
    ∃ b i,i ≤ 2^n ∧ mark x (n+1) j=mark (step x b) n i := by
  rw [pow_succ] at h
  by_cases k : j ≤ 2^n
  · exact ⟨false,j,k,by simp [above,offset]⟩
  exact ⟨true,j-2^n,by omega,by rw [above];simp [offset,Nat.add_sub_of_le (by omega : 2^n ≤ j)]⟩

theorem markFront (h : Geometry.reaches (w.site 36).val (t-36) x.val)
    (lo : 36 ≤ t) (b : j ≤ 2^n) :
    frontier w (t+n-36) (mark x n j) := by
  induction n generalizing t x j with
  | zero =>
    rw [Nat.add_zero]
    refine ⟨x,h,?_⟩
    simp only [mark,pow_zero,mul_one,AliasSite,Geometry.same] at b ⊢
    omega
  | succ n ih =>
    obtain ⟨r,i,k,e⟩ := splitMark x b
    rw [e,show t+(n+1)=t+1+n by omega]
    exact ih (branchStep lo h) (by omega) k

theorem targetMark (w : Path) (lo : 36 ≤ t) (b : j ≤ 2^n) :
    frontier w (t+n-36) (mark (w.site t) n j) := by
  have q := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at q
  exact markFront q lo b
#print axioms makeIndex
#print axioms targetMark
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
