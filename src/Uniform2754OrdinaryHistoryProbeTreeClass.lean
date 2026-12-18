import Uniform2754OrdinaryHistoryProbeTreeIsolate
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

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem classify (xs : List Bool) :
    (∃ b,xs = List.replicate xs.length b) ∨ ∃ e b,xs = address e b := by
  induction xs with
  | nil => exact Or.inl ⟨false,rfl⟩
  | cons a xs ih =>
    rcases ih with ⟨b,h⟩|⟨e,b,rfl⟩
    · cases xs with
      | nil => exact Or.inl ⟨a,rfl⟩
      | cons c xs =>
        by_cases u : b=a
        · subst b
          exact Or.inl ⟨a,by rw [List.length_cons,List.replicate_succ];exact congrArg (List.cons a) h⟩
        have k : b=(!a) := by cases a <;> cases b <;> simp_all
        right
        refine ⟨.joint xs.length,a,?_⟩
        rw [address,←k]
        exact congrArg (List.cons a) h
    exact Or.inr ⟨.inside a e,b,rfl⟩

theorem interior (lo : 36 ≤ t) {u : ↥(entire w)}
    (e : Boundary) (time : 36+u.val.1.val=t+1+layer e)
    (site : u.val.2=parentAt e (Sibling w t)) :
    u ∈ sitesOf w lo := by
  have h : e ∈ internal (45-t) := (inside _ _).mpr (by omega)
  refine mem_image.mpr ⟨⟨e,h⟩,mem_univ _,Subtype.ext (Prod.ext (Fin.ext ?_) ?_)⟩
  · simp only [position];omega
  exact site.symm
#print axioms classify
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
