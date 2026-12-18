import Alias29CoverOpen
import Alias29PinSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired Cover PhysicalRanks Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000
variable {H : Type}
def fork (f : FrameOf) (p : Tapes H) (i : ℕ) : Prop :=
  (∃ xs, Complete f p (i+1) (min 11 (45-i)) xs ∧ 3≤xs.length ∧
    (∀ x ∈ xs, x.i+2≤xs.length) ∧
    (xs.length≤11 → Function.Injective (fun j : Fin xs.length => (xs.get j).key))) ∨
  (i<34 ∧ ∃ y g xs ys, Split f p (i+1) y g xs ys)
theorem forkCases (f : FrameOf) (p : Tapes H) (i : ℕ)
    (e : Contacts.Joined p (45-i) (i+1) f.site) (v : ¬Visited p (i+1) f.site)
    (bad : ¬∀ b, ∃ a, Pair (p.pos a (i+1)) (step f.site b)) : fork f p i := by
  classical
  by_cases u : ∀ z, 0≤z → z<size (min 11 (45-i)) → f.blocked p (i+1) (min 11 (45-i)) z
  · obtain ⟨xs,h⟩ := Cover.physical _ _ _ _ u
    exact Or.inl ⟨xs,h,three h (min_le_left ..) bad,levels h (min_le_left ..),Cover.distinct h (min_le_left ..)⟩
  have l : i<34 := by
    by_contra n
    rw [min_eq_right (show 45-i≤11 by omega)] at u
    exact u (FrameOf.completeCover f p _ e v)
  rw [min_eq_left (show 11≤45-i by omega)] at u
  push Not at u
  obtain ⟨z,b,c,m⟩ := u
  let D := profile f p (i+1) 11
  obtain ⟨y,g,h⟩ := D.chooseGap (N:=size 11) ⟨z,b,c,(Cover.vacancy _ _ _ _ _ b c).mpr m⟩
  obtain ⟨⟨xs,xh⟩,⟨ys,yh⟩⟩ := D.bothSides (fun _ _ => ⟨le_max_left ..,min_le_left ..⟩) h
  obtain ⟨s,w,d,j⟩ := h.gap
  refine Or.inr ⟨l,y,g,xs,ys,s,w,d,xh,yh,?_⟩
  intro q q1 q2
  have lo := s.trans q1
  have hi := q2.trans_le d
  rw [show 46-(i+1)=45-i by omega]
  exact (FrameOf.frontier f p _ e v 11 (by omega) q lo hi).resolve_left ((Cover.vacancy _ _ _ _ _ lo hi).mp (j q q1 q2))
theorem beyondFork [Fintype H] [DecidableEq H] {b : Fin 11} {d : Fin 4} {w : Path} {a : H → Path}
    {r : Ranks H} {c : H → Column} {x : Column} (h : beyond b d w a r c x) :
    let i := 4*b.val+d.val
    let y := completePath w x
    fork ⟨Sibling y i,!y.dir i⟩ (paths fun j => completePath (a j) (c j)) i :=
  forkCases _ _ _ h.1 h.2.1 h.2.2.1
#print axioms beyondFork
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
