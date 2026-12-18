import Uniform2754HighSourceFrame
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {H : Type} {w : Path} {p : Tapes H} {i r j : ℕ} {d x : ℤ} {u : H}
theorem physicalRelease (time : r ≤ i+1)
    (start : (releaseFrame w i r).atSite 0 (p.pos u r) d)
    (m : (siblingFrame w i).marker p (i+1) j x u) :
    ∃ h, h<2^(i+1-r) ∧ (0 < i+1-r → 0<h) ∧ release (i+1-r) j h d := by
  obtain ⟨h,hlo,last,coord⟩ := siblingSuffix w i r time
  refine ⟨h,hlo,last,?_⟩
  have z := combineFrames (f:=releaseFrame w i r) (g:=siblingFrame w i) rfl coord m.2.2
  have e := FrameOf.advanceSite (p:=p) (a:=u) (t:=r) (i:=0) start (i+1-r+j)
  rw [zero_add,←Nat.add_assoc,Nat.add_sub_of_le time] at e
  obtain ⟨v,vlo,vhi,c⟩ := e
  have eq := Eq.trans c z
  have l := m.1
  have b := m.2.1
  change meets d (size (i+1-r+j)) (size j) ((h:ℤ)*size j)
  refine ⟨size (i+1-r+j)*d+v,size j*((h:ℤ)-1)+(1024+x),?_,?_,?_,?_,eq⟩
  · rw [mul_comm d]; omega
  · rw [mul_comm d]; omega
  · rw [mul_sub,mul_one,mul_comm (size j)];omega
  rw [mul_sub,mul_one,mul_comm (size j)];omega

theorem physicalFee {height : ℕ} {xs : List (Cover.Mark H)}
    (e : Cover.Complete (siblingFrame w i) p (i+1) height xs) (hh : height≤11)
    (z : Cover.Mark H) (mem : z ∈ xs)
    (lo : -4≤d) (hi : d≤4) (pos : 1≤r) (time : r ≤ i+1)
    (start : (releaseFrame w i r).atSite 0 (p.pos z.key r) d) :
    2^(11-(i+1-r+z.i)) ≤ (baseFee (i+1) r * priorFee d) * (if 11≤xs.length then 2 else 1) := by
  have m := (Cover.Band.Trail.after _ e _ mem).1.2
  obtain ⟨h,b,last,t⟩ := physicalRelease time start m
  rcases (ageFees lo hi pos time b last t).1 with good | ⟨_,dd,jj,v,q⟩
  · split <;> omega
  have depth := Cover.levels e hh z mem
  rw [v,q,if_pos (show 11≤xs.length by omega),dd]
  decide
#print axioms physicalFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
