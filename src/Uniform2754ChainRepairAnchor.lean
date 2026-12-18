import Uniform2754ChainRepairPaid
import Uniform2754HighSourceOrbitFirstRoleFirstPick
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

def exposedAt (B : ℕ) (w a : Contacts.Path) (u : ℕ) :=
  B≤u ∧ u≤45 ∧ ((u=B ∧ a.site B=w.site B) ∨
    ∃ z : Site,Geometry.reaches (w.site B).val (u-B) z.val ∧ AliasSite (a.site u) z)

private theorem reachTrans {x y z : ℤ} {m n : ℕ}
    (a : Geometry.reaches x m y) (b : Geometry.reaches y n z) : Geometry.reaches x (m+n) z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨v,l,u,e⟩ := a
    exact ⟨v,l,u,Eq.trans e (zeroReach b)⟩
  | succ n ih =>
    obtain ⟨v,d,t,c,e⟩ := oneStep.mp b
    exact oneStep.mpr ⟨v,d,ih t,c,e⟩

theorem stampAt (l : B ≤ s) (h : s+4≤36)
    {t : Wide.Ticket} (e : t.keeps s a w) : exposedAt B w a (s+t.d.val+1+t.j) := by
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
  change exposedAt B w a (i+1+j)
  refine ⟨by unfold i;omega,by unfold i;omega,Or.inr ⟨z,?_,?_⟩⟩
  · rw [show i+1+j-B=i+1-B+j by unfold i;omega]
    exact reachTrans e₁ e₂
  change f.atSite j (a.site (i+1+j)) (1024+x) at u
  cases r : f.reverse
  · left
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,Bool.false_eq_true,if_false,Geometry.same] at u ⊢
    omega
  · right
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,if_true,Geometry.same] at u ⊢
    omega

theorem readAt {u : ℕ} (e : exposedAt B (Event.path k r) (Event.path k x) u) :
    ∃ v : Role, B+v.lag=u ∧ contact k B r x v := by
  rcases e with ⟨l,g,⟨eq,center⟩|⟨z,⟨w,w0,ws,c⟩,aliasHit⟩⟩
  · subst u
    obtain ⟨len,ok⟩ := readBitsOk x B (46-B)
    refine ⟨⟨0,0,readBits x B (46-B)⟩,rfl,⟨by dsimp;omega,by dsimp;omega,Or.inl ⟨rfl,rfl⟩⟩,?_,ok⟩
    change (FrameOf.mk _ false).atSite 0 ((Event.path k x).site B) 0
    rw [center]
    exact FrameOf.zeroSite _
  have cond : ∃ y : ℤ,1024≤y ∧ y≤1024+size (u-B) ∧
      (FrameOf.mk ((Event.path k r).site B) false).atSite (u-B) ((Event.path k x).site u) y := by
    rcases aliasHit with q|q <;> simp only [FrameOf.atSite,Geometry.same,Geometry.orient,
      Bool.false_eq_true,if_false] at c q ⊢
    · exact ⟨1024+w,by omega,by omega,by omega⟩
    exact ⟨1025+w,by omega,by omega,by omega⟩
  obtain ⟨y,ll,hh,d⟩ := cond
  obtain ⟨len,ok⟩ := readBitsOk x u (46-u)
  refine ⟨⟨u-B,y,readBits x u (46-u)⟩,by dsimp;omega,⟨by dsimp;omega,by dsimp;omega,Or.inr ⟨ll,hh⟩⟩,?_⟩
  unfold visit
  dsimp only
  rw [Nat.add_sub_of_le l]
  exact ⟨d,ok⟩

def startsAt (a w : Contacts.Path) (s u : ℕ) :=
    s≤u ∧ u < s+4 ∧ Reentry.event a w u≠.silent ∧
      ∀ v,s ≤ v → v < u → Reentry.event a w v=.silent

theorem directAt (l : B ≤ s) (h : s+4≤36)
    (e : ¬Models a w s .dark) (first : a.site s = w.site s → s=B) :
    ∃ u, startsAt a w s u ∧ exposedAt B w a u := by
  have m : ∃ i, i<4 ∧ slot a w s i ≠ .silent := by
    by_contra! bad
    exact e ⟨trivial,bad⟩
  let i := Nat.find m
  obtain ⟨hi,hne⟩ := Nat.find_spec m
  change i < 4 at hi
  change slot a w s i ≠ .silent at hne
  have earlier (n) (hn : n < i) : slot a w s n = .silent := by
    by_contra miss
    exact Nat.find_min m hn ⟨by omega,miss⟩
  refine ⟨s+i,⟨by omega,by omega,hne,?_⟩,by omega,by omega,?_⟩
  · intro v lv iv
    simpa only [slot,Nat.add_sub_of_le lv] using earlier (v-s) (by omega)
  by_cases center : a.site (s+i)=w.site (s+i)
  · have zero : i=0 := by
      by_contra ne
      have c := (sameCenter a w s i).mpr center
      rw [show i=i-1+1 by omega,←carry,earlier _ (by omega)] at c
      contradiction
    rw [zero,Nat.add_zero] at center ⊢
    have t := first center
    exact Or.inl ⟨t,t ▸ center⟩
  refine Or.inr ⟨w.site (s+i),?_,?_⟩
  · simpa only [Nat.add_sub_of_le (show B ≤ s+i by omega)] using
      tapeReach w.site w.dir w.follows B (s+i-B)
  by_contra miss
  have diff (b c) : step (a.site (s+i)) b ≠ step (w.site (s+i)) c :=
    fun p => miss (aliasNeeded center p)
  exact hne (by simp [slot,Reentry.event,emit,center,diff])
#print axioms directAt
#print axioms stampAt
#print axioms readAt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

