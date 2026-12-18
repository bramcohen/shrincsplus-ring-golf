import Uniform2754OrdinaryHistoryProbeSignedBranch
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

def tick (k : Fin 6) : Fin 10 := ⟨4+k.val,by omega⟩
def extra (w : Path) : Probe → Finset Point
  | .later t ys => univ.image fun k : Fin 6 =>
    (tick k,trace ys (t+1) (Sibling w t) (36+(tick k).val))
  | _ => ∅

theorem extraBound (w : Path) (q : Probe) : (extra w q).card ≤ 6 := by
  cases q <;> simp only [extra] <;> first | exact card_image_le.trans (by simp) | simp

def Possible (w a : Path) : Probe → Prop
  | .later t ys => 36 ≤ t ∧ t < 44 ∧ ys.length = 45-t ∧
      (Pair (a.site t) (Sibling w t) ∨ branchHit (unitTape a) () ys (t+1) (Sibling w t))
  | .last i => ∃ g f,Masks.supplies (endAt a g) (endAt w f) i
  | _ => False

theorem triggered {w a : Path} (start : a.site 36≠w.site 36) {q : Probe}
    (h : Possible w a q) : UsedCommon w a ∨ ∃ z ∈ extra w q,Seen w a z := by
  cases q with
  | early | cover => exact False.elim h
  | last i =>
    obtain ⟨g,f,e⟩ := h
    exact Or.inl (guardUse start e)
  | later t ys =>
    obtain ⟨lo,up,len,p⟩ := h
    by_cases c : Pair (a.site t) (Sibling w t)
    · exact Or.inl (pairPrimary start lo up.le c)
    have miss : a.site (t+1) ≠ Sibling w t := by
      intro e
      rw [a.follows] at e
      exact c (e ▸ pairStep _ _)
    have z := tapeReach w.site w.dir w.follows 36 (t-36)
    rw [Nat.add_sub_of_le lo] at z
    obtain ⟨i,l,u,f,h⟩ := branchTrigger ys (by omega) (branchStep lo z) miss (p.resolve_left c)
    have high : i < 46 := by omega
    by_cases g : i<40
    · let d : Fin 10 := ⟨i-36,by omega⟩
      have r : frontier w d.val (a.site (36+d.val)) := by
        change frontier w (i-36) (a.site (36+(i-36)))
        rw [show 36+(i-36)=i by omega]
        exact f
      left
      apply usedAt d r
      rw [actors,if_pos (by dsimp [d];omega : d.val<4)]
      exact mem_filter.mpr ⟨mem_univ _,r⟩
    let k : Fin 6 := ⟨i-40,by omega⟩
    right
    refine ⟨_,mem_image_of_mem _ (mem_univ k),?_⟩
    change frontier w (tick k).val (trace ys (t+1) (Sibling w t) (36+(tick k).val)) ∧
      a.site (36+(tick k).val) = trace ys (t+1) (Sibling w t) (36+(tick k).val)
    rw [show 36+(tick k).val=i by dsimp [tick,k];omega,
      show (tick k).val=i-36 by dsimp [tick,k];omega,Sibling,←h]
    exact ⟨f,rfl⟩

#print axioms triggered
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
