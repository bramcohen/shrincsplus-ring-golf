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

theorem afterPair (early : Immediate (Event.tapes k a) (Event.path k r) t) (ht : t<44) (miss : repair t k n a r) :
    ∃ i l, i ≠ l ∧ At k t r (0,0) (a i) ∧ At k t r (0,1) (a l) := by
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

private theorem oneBit (hb : b ≤ 1)
    (pin : (firstFrame k r j).atSite 1 ((Event.path k x).site (j+1+1)) 1026)
    (hit : At k (j+1) r (0,b) x) : b=0 := by
  let f := firstFrame k r j
  let w := Event.path k r
  let z := (Event.path k x).site (j+1+1)
  have a : f.atSite 0 (w.site (j+1)) 1 := anchor k r j
  have p : f.atSite 1 z 1026 := pin
  have h : (FrameOf.mk (Sibling w (j+1)) (!(w.dir (j+1)))).atSite 0 z (1024+(b:ℤ)) := hit.2.2
  cases e : f.reverse <;> cases g : w.dir (j+1) <;>
    simp [FrameOf.atSite,Geometry.orient,Geometry.same,Sibling,Alias29.step,size,e,g] at a p h <;> omega

theorem postPin (lt : j<t) (age : c≤1) (hb : b≤1) (hy : y≤2^c)
    (pin : At k j r (c,y) x) (hit : At k t r (0,b) x) :
    (t=j+1 ∧ c=1 ∧ y=2 ∧ b=0) ∨ (t=j+9 ∧ y=0) ∨ j+10≤t := by
  by_cases late : j+10≤t
  · exact Or.inr (Or.inr late)
  obtain ⟨d,rfl⟩ : ∃ d,t=j+d := ⟨t-j,by omega⟩
  have ld : 1 ≤ d := by omega
  obtain ⟨u,lu,hu,src⟩ := Ahead.siblingLift (t:=j) ld rfl k r
  have atLater : (firstFrame k r (j+d)).atSite 0 ((Event.path k x).site (j+1+(d+0))) (1024+(b:ℤ)) := by
    rw [show j+1+(d+0)=j+d+1+0 by omega]
    exact hit.2.2
  obtain ⟨w,l,h,_,_,site⟩ := Ahead.translated (g:=firstFrame k r (j+d)) (by decide) src atLater
    (by omega) (by change (b:ℤ) ≤ 1;omega) lu hu
  have mark : (firstFrame k r j).marker (solo k x) (j+1) c y () :=
    ⟨by omega,by unfold size;exact_mod_cast hy,pin.2.2⟩
  by_cases e : d ≤ 8
  · rcases Overlap.collides (d:=d) ld e (by omega) mark l h site with ⟨eq,here,_⟩|⟨u,_,_⟩
    · obtain rfl : d=1 := by omega
      obtain rfl : c=1 := eq
      change (y:ℤ)=2 at here
      obtain rfl : y=2 := by omega
      exact Or.inl ⟨rfl,rfl,rfl,oneBit hb pin.2.2 hit⟩
    omega
  obtain rfl : d=9 := by omega
  refine Or.inr (Or.inl ⟨rfl,?_⟩)
  obtain ⟨z,zl,zh,flight⟩ := FrameOf.advanceSite mark.2.2 (9-c)
  rw [show c+(9-c)=9 by omega] at flight
  have eq : Geometry.same (size (9-c)*(1024+y)+z) (1024+w) := Eq.trans flight site
  interval_cases c <;> norm_num [Geometry.same,size] at eq l h hy zh <;> interval_cases y <;> norm_num at eq <;> omega

#print axioms postPin
#print axioms afterPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
