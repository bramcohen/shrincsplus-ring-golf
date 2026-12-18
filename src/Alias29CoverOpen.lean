import Alias29CoverGap
import Alias29CoverComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Finset Contacts Batch Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
theorem vacancy {H : Type} (p : Tapes H) (f : FrameOf) (t h : ℕ)
    (z : ℤ) (lo : 0≤z) (hi : z < size h) :
    (profile f p t h).vacant z ↔ ¬ f.blocked p t h z := by
  apply not_congr
  constructor
  · rintro ⟨x,⟨u,m⟩,v,w⟩
    exact ⟨x.i,u,x.x,x.key,m,(max_le_iff.mp v).2,(lt_min_iff.mp w).2⟩
  rintro ⟨i,u,x,a,m,v,w⟩
  exact ⟨⟨i,x,a⟩,⟨u,m⟩,max_le lo v,lt_min hi w⟩
structure Split {H : Type} (f : FrameOf) (p : Tapes H) (t : ℕ) (y g : ℤ)
    (xs ys : List (Mark H)) : Prop where
  start : 0≤y
  pos : 0<g
  bound : y+g≤2048
  before : ((profile f p t 11).side y).Trail (g-1) y (-1) 0 xs
  after : (((profile f p t 11).flip 2048).side (2048-y-g)).Trail g (2048-y-g) (-1) 0 ys
  needs : ∀ z, y≤z → z<y+g → f.openSite p t (46-t) 11 z
theorem selectGap (k : Fin 3) {n i : ℕ} {a : Bucket n} {r : Ticket} (e : gapAt i k n a r) :
    i < 34 ∧ ∃ y g xs ys, Split (firstFrame k r i) (Event.tapes k a) (i+1) y g xs ys := by
  obtain ⟨l,z,b,c,u,_⟩ := gapWitness k a r e
  let D := profile (firstFrame k r i) (Event.tapes k a) (i+1) 11
  obtain ⟨y,g,h⟩ := D.chooseGap (N:=size 11) ⟨z,b,c,(vacancy _ _ _ _ _ b c).mpr u⟩
  obtain ⟨⟨xs,xh⟩,⟨ys,yh⟩⟩ := D.bothSides (fun _ _ => ⟨le_max_left ..,min_le_left ..⟩) h
  obtain ⟨v,w,d,j⟩ := h.gap
  refine ⟨l,y,g,xs,ys,v,w,d,xh,yh,?_⟩
  intro q q1 q2
  have lo := v.trans q1
  have hi := q2.trans_le d
  rw [show 46-(i+1)=45-i by omega]
  exact (firstCone k a r e.1 11 (by omega) q lo hi).resolve_left ((vacancy _ _ _ _ _ lo hi).mp (j q q1 q2))
#print axioms selectGap
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
