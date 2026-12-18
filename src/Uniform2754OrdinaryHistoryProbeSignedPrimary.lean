import Uniform2754OrdinaryHistoryProbeSignedCommon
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

def Seen (w a : Path) (z : Point) := frontier w z.1.val z.2 ∧ a.site (36+z.1.val)=z.2
def UsedCommon (w a : Path) := ∃ z ∈ common w,Seen w a z

variable {w a : Path} {d : Fin 10} {y : Site} {t : ℕ}
theorem usedAt (d : Fin 10) (front : frontier w d.val (a.site (36+d.val)))
    (h : a.site (36+d.val) ∈ actors w d) : UsedCommon w a := by
  refine ⟨(d,_),mem_biUnion.mpr ⟨d,mem_univ _,mem_image_of_mem _ h⟩,front,rfl⟩

theorem primary (lo : 36≤t) (up : t≤44) (e : AliasSite (a.site t) (w.site t)) :
    UsedCommon w a := by
  let k : Fin 10 := ⟨t-36,by omega⟩
  have m : 36+k.val=t := by dsimp [k];omega
  have f : frontier w k.val (a.site (36+k.val)) :=
    ⟨_,tapeReach w.site w.dir w.follows 36 k.val,by rw [m];exact e⟩
  apply usedAt k f
  rw [actors]
  split
  · exact mem_filter.mpr ⟨mem_univ _,f⟩
  rw [if_neg (by omega : k.val ≠ 9)]
  exact mem_filter.mpr ⟨mem_univ _,by rw [m];exact e⟩

theorem center (start : a.site 36 ≠ w.site 36) (lo : 36≤t) (up : t≤44)
    (h : a.site t=w.site t) : UsedCommon w a := by
  induction t with
  | zero => omega
  | succ t ih =>
    have l : 36≤t := by
      by_contra! k
      exact start (by rw [show 36=t+1 by omega];exact h)
    by_cases b : a.site t=w.site t
    · exact ih l (by omega) b
    rw [a.follows,w.follows] at h
    exact primary l (by omega) (aliasNeeded b h)

theorem pairPrimary (start : a.site 36 ≠ w.site 36) (lo : 36≤t) (up : t≤44)
    {b : Bool} (p : Pair (a.site t) (step (w.site t) b)) : UsedCommon w a := by
  by_cases h : a.site t=w.site t
  · exact center start lo up h
  apply primary lo up
  rcases p with p|p <;> exact aliasNeeded h p.symm

#print axioms pairPrimary
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
