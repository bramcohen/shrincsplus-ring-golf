import Uniform2754OutsideTripleOverlapMarkerPrice
import Uniform2754OutsideTripleOwnerTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Function Window
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_add size_pos different)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {k : Fin 3} {t c u v m d a b : ℕ} {x y r : Ticket}

theorem apart (hv : v ≤ 11) (lo : a < b) (near : (b:ℤ) < a + size (11-v))
    (ha : At k t r (c,a) x) (hb : At k t r (c,b) y) :
    (Event.path k x).site (t+1+c+v) ≠ (Event.path k y).site (t+1+c+v) := by
  intro eq
  let f := firstFrame k r t
  obtain ⟨w,wl,wh,e⟩ := FrameOf.advanceSite (f:=f) (p:=solo k x) (a:=())
    (t:=t+1) (i:=c) ha.2.2 v
  obtain ⟨l,ll,lh,g⟩ := FrameOf.advanceSite (f:=f) (p:=solo k y) (a:=())
    (t:=t+1) (i:=c) hb.2.2 v
  have z : (solo k x).pos () (t+1+(c+v)) = (solo k y).pos () (t+1+(c+v)) := by
    rw [←Nat.add_assoc];exact eq
  rw [z] at e
  have s := e.trans g.symm
  dsimp only at s
  rw [mul_add,mul_add] at s
  have nn := size_pos v
  have q := mul_le_mul_of_nonneg_left (show (a:ℤ)+1 ≤ b by omega) (show 0 ≤ size v by omega)
  have p := mul_le_mul_of_nonneg_left (show (b:ℤ)+1 ≤ a + size (11-v) by omega)
      (show 0 ≤ size v by omega)
  rw [mul_add,mul_one] at q
  rw [mul_add,mul_one,mul_add,←size_add,show v+(11-v)=11 by omega] at p
  change _ ≤ _ + (2048:ℤ) at p
  exact different (by omega) (by omega) s

def segment (k : Fin 3) (t : ℕ) (r : Ticket) (c d v : ℕ) (x : Ticket) :=
  ∃ a, d ≤ a ∧ (a:ℤ) < d+size (11-v) ∧ At k t r (c,a) x

theorem segmentSite (hv : v ≤ 11) (hx : segment k t r c d v x)
    (hy : segment k t r c d v y)
    (eq : (Event.path k x).site (t+1+c+v) = (Event.path k y).site (t+1+c+v)) :
    (Event.path k x).site (t+1+c) = (Event.path k y).site (t+1+c) := by
  obtain ⟨a,al,ah,ax⟩ := hx
  obtain ⟨b,bl,bh,by'⟩ := hy
  rcases lt_trichotomy a b with l|l|l
  · exact (apart hv l (by omega) ax by' eq).elim
  · subst b;exact FrameOf.siteUnique ax.2.2 by'.2.2
  exact (apart hv l (by omega) by' ax eq.symm).elim
#print axioms segmentSite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
