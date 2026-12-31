import Uniform2754HighSourceJointPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2400000
variable (s : Shape) (f : FrameOf) (k : Fin 3) (t : ℕ)
def marker (j : ℕ) (z : ℤ) (x : Ticket) :=
 f.atSite j ((Event.path k x).site (t+j)) z
def starts : Prefix s f k t :=
 ⟨marker f k t s.a 1024,marker f k t 1 1025,marker f k t (s.b+1) (2*(1024+size s.b)),
  fun _ e => e,fun _ e => e,fun _ e => e⟩
theorem spent (x : Ticket) (m : marker f k t s.b (1024+size s.b) x)
  (b : (Event.path k x).dir (t+s.b)=f.turnBit false) :
  (starts s f k t).C x := by
 change f.atSite (s.b+1) ((Event.path k x).site (t+(s.b+1))) (2*(1024+size s.b))
 rw [←Nat.add_assoc,Path.follows,b]
 simpa only [Bool.toNat_false,Nat.cast_zero,add_zero] using f.stepSite m false
#print axioms spent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
