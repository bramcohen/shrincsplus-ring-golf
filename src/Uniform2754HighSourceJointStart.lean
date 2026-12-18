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

theorem fix {j d : ℕ} (lo : j≤d) (hi : t+d≤44) (z : ℤ) :
    stableUntil k (t+j) (t+d) (marker f k t j z) := by
  intro x b e
  unfold marker at *
  rw [←drawSite k _ _ (by omega),Window.rewriteBits,Equiv.apply_symm_apply]
  rw [Window.patchStart _ _ _ _ _ (by omega),drawSite k _ _ (by omega)]
  exact e

def starts : Prefix s f k t :=
  ⟨marker f k t s.a 1024,marker f k t 1 1025,marker f k t (s.b+1) (2*(1024+size s.b)),
   fun _ e => e,fun _ e => e,fun _ e => e⟩

theorem spent (x : Ticket) (m : marker f k t s.b (1024+size s.b) x)
    (b : (Event.path k x).dir (t+s.b)=f.turnBit false) :
    (starts s f k t).C x := by
  change f.atSite (s.b+1) ((Event.path k x).site (t+(s.b+1))) (2*(1024+size s.b))
  rw [←Nat.add_assoc,Path.follows,b]
  simpa only [Bool.toNat_false,Nat.cast_zero,add_zero] using f.stepSite m false

theorem startRole {d : ℕ} {r : Site} (lo : 2≤d) (hi : t+d≤44)
    (a : d≤9 → aimed (orient f.reverse f.site.val r.val d) d) :
    Role (starts s f k t) d r := by
  have l : s.a≤1 := by cases s <;> decide
  have u : s.b≤1 := by cases s <;> decide
  exact ⟨lo,hi,a,fix f k t (j:=s.a) (by omega) hi 1024,
    fix f k t (j:=1) (by omega) hi 1025,
    fix f k t (j:=s.b+1) (by omega) hi (2*(1024+size s.b))⟩
#print axioms spent
#print axioms startRole
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
