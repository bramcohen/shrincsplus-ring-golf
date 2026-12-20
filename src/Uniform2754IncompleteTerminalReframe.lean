import Uniform2754IncompleteTerminalMarker
import Uniform2754IncompleteTerminalGuard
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
variable {x : Ticket} {v w : Role} {bs : List Bool}

def reframe (B : ℕ) (bs : List Bool) (w : Role) : Role :=
  ⟨44-B+w.lag,1024+offset false w.lag (loc B (origin bs) 44).val (w.offset-1024),w.bits⟩

theorem freshContact (f : fresh k r x) :
    ∃ w, contact k 44 r x w ∧ 1024 ≤ w.offset ∧ w.offset ≤ 1024 + size w.lag := by
  have h : ∃ i, Masks.supplies (Event.terminal k x) (Event.terminal k r) i := by
    rcases f.1 with a|a|a|⟨d,a⟩
    · exact ⟨2,Or.inl a⟩
    · exact ⟨0,a⟩
    · exact ⟨1,a⟩
    cases d
    · exact ⟨2,Or.inr a⟩
    exact ⟨3,Or.inr a⟩
  obtain ⟨i,sup⟩ := h
  obtain ⟨w,hw,z⟩ := read (k:=k) (r:=r) (x:=x) (B:=44) le_rfl
    (byProbe (q:=.last i) le_rfl trivial sup)
  refine ⟨w,⟨hw,z⟩,hw.2.2.resolve_left ?_⟩
  rintro ⟨l,o⟩
  have a := z.1
  rw [l,o,Nat.add_zero] at a
  apply f.2
  apply Fin.ext
  simp only [FrameOf.atSite,orient,Geometry.same,Bool.false_eq_true,if_false,size] at a
  norm_num at a
  omega

theorem reframeEq (lo : 36 ≤ B) (hi : B ≤ 44) (z : contact k B r x v)
    (eq : bs = readBits r B (46-B)) (u : contact k 44 r x w)
    (l : 1024 ≤ w.offset) (h : w.offset ≤ 1024+size w.lag) : v = reframe B bs w := by
  obtain ⟨q,a,b,p⟩ := primaryReach k r hi
  have sm := size_mono (show 44-B ≤ 9 by omega)
  change size (44-B) ≤ 512 at sm
  have pos : ((loc B (origin bs) 44).val : ℤ) = q := by
    rw [eq,(targetTracks k r (B:=B) (by omega)).pos (show B+0 ≤ 44 from hi) (by decide)]
    unfold Geometry.same at p
    simp only [normal,siteAt]
    omega
  have o := interval (d:=w.lag) (y:=w.offset-1024) false a b (by omega) (by omega)
  have atW := u.2.1
  have t := translate (s:=(Event.path k r).site B) (u:=(Event.path k r).site 44)
    (p:=(Event.path k x).site (44+w.lag)) (d:=w.lag) (y:=w.offset-1024) (rev:=false)
    p (by rw [show 1024+(w.offset-1024)=w.offset by omega];exact atW)
  apply uniqueContact lo z
  rw [reframe,pos]
  have len := u.1.2.1
  have bound := u.1.1
  refine ⟨⟨by dsimp; omega,by dsimp; omega,Or.inr ⟨by dsimp;omega,by dsimp;omega⟩⟩,?_⟩
  unfold visit
  dsimp only
  rw [show B+(44-B+w.lag) = 44+w.lag by omega]
  exact ⟨t,u.2.2⟩

#print axioms freshContact
#print axioms reframeEq
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
