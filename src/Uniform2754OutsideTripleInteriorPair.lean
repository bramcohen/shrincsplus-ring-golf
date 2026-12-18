import Uniform2754OutsideTripleAheadShort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Window
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {t j c b y n : ℕ} {k : Fin 3} {x r : Ticket} {a : Bucket n}

private theorem turnSite (f : FrameOf) (i : Site) (d : Bool)
    (p : Geometry.same i.val (f.site.val + (1024:ℤ)+(f.turnBit d).toNat)) :
    f.atSite 0 i (1024+(d.toNat:ℤ)) := by
  cases d <;> cases e : f.reverse <;>
    simp [FrameOf.atSite,Geometry.orient,FrameOf.turnBit,Geometry.same,size,e] at p ⊢ <;> omega

theorem pairHit (h : deepAt j k n a r) (lt : t<j) (miss : repair t k n a r) :
    ∃ i l, i ≠ l ∧ At k t r (0,0) (a i) ∧ At k t r (0,1) (a l) := by
  have early := (h.2.2.2.2 t lt).resolve_left miss.2
  have ht := h.2.1
  have atBit (d : Bool) : ∃ i, At k t r (0,d.toNat) (a i) := by
    obtain ⟨i,hi⟩ := early ((firstFrame k r t).turnBit d)
    have ne : (Event.tapes k a).pos i (t+1) ≠ Sibling (Event.path k r) t :=
      fun e => miss.2 (Or.inl ⟨_,e⟩)
    have site := turnSite (firstFrame k r t) _ d (alternativePair _ _ ne hi)
    have mk : (firstFrame k r t).marker (Event.tapes k a) (t+1) 0 d.toNat i :=
      ⟨by omega,by cases d <;> decide,site⟩
    exact ⟨i,by change t+1+0 ≤ 45;omega,originAge mk,site⟩
  obtain ⟨i,hi⟩ := atBit false
  obtain ⟨l,hl⟩ := atBit true
  refine ⟨i,l,?_,hi,hl⟩
  rintro rfl
  have e := Repair.one (a:=a) (h:=i) ((mem_tokens _).mpr ⟨by decide,by decide⟩)
    ((mem_tokens _).mpr ⟨by decide,by decide⟩) hi hl
  exact (by decide : (0,false.toNat) ≠ (0,true.toNat)) e

theorem pairNo (dpos : t < j) (gap : j+c ≤ t+8+b) (age : c ≤ 1)
    (lo : b ≤ 1) (hi : y ≤ 2^c) (from0 : At k t r (0,b) x) (next : At k j r (c,y) x) :
    False := by
  let d := j-t
  have ld : 1 ≤ d := by unfold d;omega
  have eq : j=t+d := by unfold d;omega
  obtain ⟨u,lu,hu,src⟩ := Ahead.siblingLift ld eq k r
  have atLater : (firstFrame k r j).atSite c ((Event.path k x).site (t+1+(d+c))) (1024+(y:ℤ)) := by
    rw [show t+1+(d+c)=j+1+c by omega]
    exact next.2.2
  obtain ⟨w,l,h,_,_,site⟩ := Ahead.translated (g:=firstFrame k r j) age src atLater
    (by omega) (by unfold size; exact_mod_cast hi) lu hu
  have mark : (firstFrame k r t).marker (solo k x) (t+1) 0 b () :=
    ⟨by omega,by change (b:ℤ) ≤ 1;omega,from0.2.2⟩
  by_cases e : d+c ≤ 8
  · rcases Overlap.collides (by omega) e (by omega) mark l h site with ⟨u,_,_⟩|⟨u,_,_⟩ <;> omega
  have nine : d+c=9 := by omega
  have one : b=1 := by omega
  rw [nine] at l h site
  rw [one] at mark
  obtain ⟨z,s,q,u⟩ := Geometry.lift (FrameOf.advanceSite mark.2.2 (8+1))
  have p : Geometry.same z (1024+w) := Eq.trans u site
  norm_num [Geometry.same,size] at s q p l h
  omega

#print axioms pairHit
#print axioms pairNo
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
