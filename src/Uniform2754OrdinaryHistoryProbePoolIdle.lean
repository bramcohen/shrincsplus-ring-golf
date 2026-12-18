import Uniform2754OrdinaryHistoryProbePoolExtend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance idleProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (rho : Ranks J) (w : Path) (d : Rim.Draw J)
variable {B : Finset Probe} {t : ℕ} {L : List Rim.Label}

theorem pointIff (lo : 36 ≤ t) (f : ℕ → Bool) (b : Bool)
    {q : Probe} (future : Rim.future (t+1) q) (need : required q) :
    Rim.atPoint rho w t b f d q ↔
      ((b=w.dir t ∧ f t= !b) ∧ Rim.respondAt rho w d (Rim.firstOff (extendBits w t f) w) q) := by
  cases q with
  | early | cover => exact False.elim need
  | last i =>
    rw [Rim.atPoint,Rim.moving,Rim.respondAt,extendsIff f w t lo le_rfl,and_assoc]
  | later s ys =>
    have l : t < s := future
    have h : s < 44 := need.2.1
    rw [Rim.atPoint,if_neg l.ne,Rim.moving,←extendsIff f w t lo h.le,Rim.respondAt,and_assoc]
    exact and_congr_right fun _ => and_congr_right fun g =>
      or_congr (extendsOff f w t lo l h g) Iff.rfl

def still (t : ℕ) (b : Bool) (f : ℕ → Bool) (Q : Finset Probe) :=
  ∀ q ∈ Q,¬(required q ∧ Rim.atPoint rho w t b f d q)

theorem stillIff (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) (f : ℕ → Bool) (b : Bool) :
    still rho w d t b f (Rim.tags B t (p::L)) ↔
      (p.1=false ∨ ¬(b= !(w.dir t) ∧ (f t= !b ∨ rho.goal t ≤ rho.helper d.2 t))) ∧
      ((b=w.dir t ∧ f t= !b) → safe rho w d B (t+1) L (Rim.firstOff (extendBits w t f) w)) := by
  rw [still,Rim.tags,forall_mem_union]
  apply and_congr
  · cases k : p.1 <;> simp [Rim.badge,required,Rim.atPoint,lo,hi]
  constructor
  · intro h g q m z
    exact h q m ⟨z.1,(pointIff rho w d lo f b (Rim.tagDate guard L (t+1) q m) z.1).mpr ⟨g,z.2⟩⟩
  intro h q m z
  have y := (pointIff rho w d lo f b (Rim.tagDate guard L (t+1) q m) z.1).mp z.2
  exact h y.1 q m ⟨z.1,y.2⟩

#print axioms stillIff
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
