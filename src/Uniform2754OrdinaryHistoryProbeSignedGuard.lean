import Uniform2754OrdinaryHistoryProbeSignedPrimary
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

variable {w a : Path}

theorem guardBranch (start : a.site 36 ≠ w.site 36)
    {b c : Bool} (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) c)) :
    UsedCommon w a := by
  have eq : step (a.site 44) (a.dir 44)=a.site 45 := (a.follows 44).symm
  rw [eq] at p
  by_cases e : a.site 45 = step (w.site 44) b
  · exact pairPrimary start (t:=44) (by decide) (by decide)
      ((eq.trans e) ▸ pairStep _ _)
  have v : AliasSite (a.site 45) (step (w.site 44) b) := by
    rcases p with p|p <;> exact aliasNeeded e p.symm
  have u : reaches (w.site 36).val 9 (step (w.site 44) b).val := by
    rw [show 9 = 8+1 by rfl,oneStep]
    exact ⟨_,_,tapeReach w.site w.dir w.follows 36 8,bitNat b,by simp [child,step,Geometry.same]⟩
  apply usedAt (a:=a) (w:=w) (9 : Fin 10) ⟨_,u,v⟩
  change a.site 45 ∈ edge (w.site 44) 3
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have k := bitNat b
  unfold bit at k
  rcases v with v|v
  · refine ⟨b.toNat,by omega,?_⟩
    simp only [step,Geometry.same] at v ⊢
    omega
  refine ⟨b.toNat+1,by omega,?_⟩
  simp only [step,Geometry.same] at v ⊢
  omega

theorem guardUse (start : a.site 36 ≠ w.site 36)
    {g f : GuardWord} {i : Fin 4}
    (h : Masks.supplies (endAt a g) (endAt w f) i) : UsedCommon w a := by
  have branch {b c d : Bool}
      (e : step (step (a.site 44) (a.dir 44)) d = step (step (w.site 44) b) c) :
      UsedCommon w a := guardBranch start (e ▸ pairStep _ _)
  have side {b c : Bool} (e : step (a.site 44) b = step (w.site 44) c) : UsedCommon w a :=
    pairPrimary start (t:=44) (by decide) (by decide) (e ▸ pairStep _ _)
  unfold Masks.supplies at h
  split at h
  · rcases h with h|⟨h,_⟩ <;> exact branch h
  split at h
  · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact branch h
  rcases h with (h|⟨h,_⟩)|h
  · exact side h
  · exact side h
  exact guardBranch start h
#print axioms guardUse
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
