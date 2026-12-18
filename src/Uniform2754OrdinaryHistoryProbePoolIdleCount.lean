import Uniform2754OrdinaryHistoryProbePoolFollow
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


local instance stillProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (rho : Ranks J) (w : Path) (d : Rim.Draw J)
variable {B : Finset Probe} {t n : ℕ} {L : List Rim.Label}

def escapes (t : ℕ) (p : Rim.Label) : ℚ :=
  if p.1 then if rho.helper d.2 t < rho.goal t then 1 else 0 else 2

theorem idleCount (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) (b : Bool) (size : t+n=44) :
    (∑ z : Fin n → Bool,if still rho w d t b (suffixBit t z) (Rim.tags B t (p::L))
      then (1:ℚ) else 0) =
      if b=w.dir t then 2^(43-t)+(quietTotal rho w d B (t+1) L:ℚ)
      else 2^(43-t)*escapes rho d t p := by
  let g : Bool × Center.Word → ℚ := fun r =>
    if (p.1=false ∨ ¬(b= !(w.dir t) ∧ (r.1= !b ∨ rho.goal t ≤ rho.helper d.2 t))) ∧
        ((b=w.dir t ∧ r.1= !b) → safe rho w d B (t+1) L (Rim.firstOff r.2 w))
    then 1 else 0
  have e := projectSum w lo hi size g
  refine Eq.trans ?_ (e.trans ?_)
  · apply sum_congr rfl
    intro z _
    exact if_congr (stillIff rho w d guard lo hi p _ b) rfl rfl
  rw [sum_product,Fintype.sum_bool,←followsCount rho w d lo hi B L]
  have mass := followsMass w lo hi
  cases b <;> cases h : w.dir t <;> cases k : p.1 <;>
    by_cases m : rho.helper d.2 t < rho.goal t <;>
    simp [g,h,k,m,escapes,not_le,mass,add_comm] <;> ring

#print axioms idleCount
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
