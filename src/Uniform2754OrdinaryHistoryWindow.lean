import Uniform2754OrdinaryHistorySource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

theorem anchor (k : Fin 3) (r : Ticket) (j : ℕ) :
    (firstFrame k r j).atSite 0 ((Event.path k r).site (j+1)) 1 := by
  rw [Path.follows]
  cases e : (Event.path k r).dir j <;>
    simp [firstFrame,FrameOf.atSite,Sibling,orient,Geometry.same,size,e,step]

variable {w a : Path} {f : FrameOf} {t d : ℕ}

theorem cone (h : f.atSite 0 (w.site t) 1) (d : ℕ) :
    ∃ x : ℕ,2^d ≤ x ∧ x < 2^(d+1) ∧ f.atSite d (w.site (t+d)) x := by
  refine ⟨2^d+encode d (turned f w t d),Nat.le_add_right _ _,?_,?_⟩
  · rw [pow_succ]
    have := small d (turned f w t d)
    omega
  simpa only [zero_add,one_mul] using flight (x:=1) h d

theorem aliasWindow (h : f.atSite 0 (w.site t) 1)
    (u : AliasSite (a.site (t+d)) (w.site (t+d))) :
    ∃ y : ℕ,window d y ∧ f.atSite d (a.site (t+d)) y := by
  obtain ⟨x,l,r,e⟩ := cone h d
  have g : f.atSite d (a.site (t+d)) (↑(x+1024:ℕ)) ∨
      f.atSite d (a.site (t+d)) (↑(x+1025:ℕ)) := by
    cases q : f.reverse <;> simp [AliasSite,FrameOf.atSite,Geometry.same,orient,q] at u e ⊢ <;> omega
  rcases g with g|g
  · exact ⟨x+1024,Or.inr (by omega),g⟩
  exact ⟨x+1025,Or.inr (by omega),g⟩

theorem pairWindow (h : f.atSite 0 (w.site t) 1) (o : Bool) (d : ℕ) :
    ∃ y : ℕ,window (d+1) y ∧ f.atSite (d+1)
      (pairSite (w.site (t+d+1)) (w.dir (t+d)) o) y := by
  obtain ⟨x,l,r,e⟩ := cone h d
  have v := f.stepSite e (f.turnBit (w.dir (t+d)))
  rw [unturn,←Path.follows] at v
  let b := (f.turnBit (w.dir (t+d))).toNat
  let y := 2*x+1024+(if o then 2-2*b else 1)
  refine ⟨y,Or.inr ?_,?_⟩
  · have : b ≤ 1 := by unfold b;cases f.turnBit (w.dir (t+d)) <;> decide
    unfold y
    rw [pow_succ] at r
    rw [pow_succ _ (d+1),pow_succ _ d]
    split <;> omega
  unfold y b
  cases q : f.reverse <;> cases j : w.dir (t+d) <;> cases o <;>
    simp [FrameOf.atSite,Geometry.same,orient,q,FrameOf.turnBit,j,pairSite] at v ⊢ <;> omega

theorem demandWindow (h : f.atSite 0 (w.site t) 1)
    (hd : 1 ≤ d) (u : Demand a w (t+d)) :
    ∃ y : ℕ,window d y ∧ f.atSite d (a.site (t+d)) y := by
  rcases u with u|⟨l,o,p,q⟩
  · exact aliasWindow h (usedAlias _ _ u)
  obtain _|d := d
  · omega
  rw [q,show l=t+d by omega,←Nat.add_assoc]
  exact pairWindow h o d

#print axioms anchor
#print axioms demandWindow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
