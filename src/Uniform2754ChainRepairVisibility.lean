import Uniform2754ChainRepairJoint
import Uniform2754ChainRepairChart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

private theorem chainReach {x y z : ℤ} {m n : ℕ}
    (a : Geometry.reaches x m y) (b : Geometry.reaches y n z) : Geometry.reaches x (m+n) z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨v,l,u,e⟩ := a
    exact ⟨v,l,u,Eq.trans e (zeroReach b)⟩
  | succ n ih =>
    obtain ⟨v,d,t,c,e⟩ := oneStep.mp b
    exact oneStep.mpr ⟨v,d,ih t,c,e⟩

theorem directVisible (l : B ≤ s) (h : s+4≤36)
    (e : ¬Models a w s .dark) : visible B w a := by
  by_contra bad
  apply e
  refine ⟨trivial,?_⟩
  intro i hi
  have neq : a.site (s+i) ≠ w.site (s+i) :=
    fun p => bad (together (by omega) (by omega) p)
  have diff (b c) : step (a.site (s+i)) b ≠ step (w.site (s+i)) c :=
    fun p => bad (localHit (by omega) (by omega) (aliasNeeded neq p))
  simp [slot,Reentry.event,emit,neq,diff,Run.atSlot]

theorem stampVisible (l : B ≤ s) (h : s+4≤36)
    {t : Wide.Ticket} (e : t.keeps s a w) : visible B w a := by
  obtain ⟨x,hx,b,u⟩ := inGroup.hit e
  let i := s+t.d.val
  let j := t.j
  let f := frame w i
  let c := if f.reverse then size j-1-x else x
  let y := size j * (f.site.val : ℤ) + c
  let z : Site := ⟨(y%2049).toNat,by omega⟩
  change x ≤ size j/2 at b
  have hv := size_pos j
  have hj : j≤8 := t.small
  have e₁ : Geometry.reaches (w.site B).val (i+1-B) f.site.val :=
    next (w:=w) (s:=w.site i) (b:= !(w.dir i)) (by unfold i;omega)
      (by simpa only [Nat.add_sub_of_le (show B ≤ i by unfold i;omega)] using
        tapeReach w.site w.dir w.follows B (i-B))
  have e₂ : Geometry.reaches f.site.val j z.val := by
    refine ⟨c,?_,?_,?_⟩
    · unfold c;split <;> omega
    · unfold c;split <;> omega
    change Geometry.same y ((y%2049).toNat:ℤ)
    unfold Geometry.same;omega
  refine Or.inr ⟨i+1+j,by unfold i;omega,by unfold i;omega,z,?_,?_⟩
  · rw [show i+1+j-B=i+1-B+j by unfold i;omega]
    exact chainReach e₁ e₂
  change f.atSite j (a.site (i+1+j)) (1024+x) at u
  cases r : f.reverse
  · left
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,Bool.false_eq_true,if_false,Geometry.same] at u ⊢
    omega
  · right
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,if_true,Geometry.same] at u ⊢
    omega

theorem continueVisible (l : B≤36) {b : Bucket n} {T : Finset (Fin n)}
    (cont : essential 36 k x b T) (i : Fin n) (hi : i∈T) :
    visible B (Event.path k x) (Event.path k (b i)) := by
  obtain ⟨q,h,p,_⟩ := cont.2 i hi
  cases q with
  | early | cover => exact False.elim h
  | last j => exact byProbe (by omega) (q:=.last j) trivial p
  | later j ys =>
    exact byProbe (by omega) (q:=.later j ys) (l.trans p.1) ⟨l.trans p.1,p.2⟩
#print axioms directVisible
#print axioms stampVisible
#print axioms continueVisible
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

