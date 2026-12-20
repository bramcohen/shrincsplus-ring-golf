import Uniform2754IncompleteTerminalSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {x : Ticket} {v w : Role}

def face (k : Fin 3) (B : ℕ) (r : Ticket) : FrameOf :=
  ⟨(Event.path k r).site B,false⟩

theorem band (z : contact k B r x v) (a : 1024 ≤ v.offset ∧ v.offset ≤ 1024 + size v.lag) :
    (face k B r).marker (solo k x) B v.lag (v.offset-1024) () := by
  refine ⟨by omega,by omega,?_⟩
  rw [show 1024+(v.offset-1024)=v.offset by omega]
  exact z.2.1

theorem centerExcludes (z : (face k B r).atSite 0 ((Event.path k x).site B) 0)
    (a : 1024 ≤ v.offset ∧ v.offset ≤ 1024 + size v.lag)
    (u : contact k B r x v) (h : v.lag ≤ 9) : False := by
  have adv := FrameOf.advanceSite (p:=solo k x) (a:=()) (t:=B) z v.lag
  rw [Nat.zero_add] at adv
  obtain ⟨d,l,g,q⟩ := adv
  have o : (face k B r).atSite v.lag ((solo k x).pos () (B+v.lag)) v.offset := u.2.1
  have sm := size_mono h
  change size v.lag ≤ 512 at sm
  rw [mul_zero,zero_add] at q
  unfold FrameOf.atSite Geometry.same at o
  unfold Geometry.same at q
  omega

theorem uniqueContact (lo : 36 ≤ B) (z : contact k B r x v) (a : contact k B r x w) :
    v = w := by
  have lv : v.lag ≤ 9 := by have := z.1.1;omega
  have lw : w.lag ≤ 9 := by have := a.1.1;omega
  have site : v.lag = w.lag ∧ v.offset = w.offset := by
    rcases z.1.2.2 with c|d
    · rcases a.1.2.2 with m|n
      · omega
      have q := z.2.1
      rw [c.1,c.2,Nat.add_zero] at q
      exact (centerExcludes q n a lw).elim
    rcases a.1.2.2 with m|n
    · have q := a.2.1
      rw [m.1,m.2,Nat.add_zero] at q
      exact (centerExcludes q d z lv).elim
    have eq := FrameOf.oneMark (band z d) (band a n) lv lw
    omega
  have turns := z.2.2
  rw [site.1] at turns
  have bits := turnUnique (by have := z.1.2.1;have := a.1.2.1;omega) turns a.2.2
  obtain ⟨lag,offset⟩ := site
  cases v; cases w; congr

theorem exactRole (lo : 36 ≤ B) (z : contact k B r x v)
    {i : ℕ} {y : ℤ} (h : B+i ≤ 45)
    (pos : (i=0 ∧ y=0) ∨ (1024 ≤ y ∧ y ≤ 1024+size i))
    (atY : (face k B r).atSite i ((Event.path k x).site (B+i)) y) :
    v = ⟨i,y,readBits x (B+i) (46-(B+i))⟩ := by
  obtain ⟨len,u⟩ := readBitsOk x (B+i) (46-(B+i))
  exact uniqueContact lo z ⟨⟨h,by dsimp only;omega,pos⟩,atY,u⟩

#print axioms exactRole
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
