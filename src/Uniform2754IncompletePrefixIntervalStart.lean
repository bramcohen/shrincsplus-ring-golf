import Uniform2754IncompletePrefixExactFollow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

def intervalStart (y : ℤ) (u : Spot) (i : ℕ) :=
  (2*u.2-1)*size (10-u.1+i)-size i*y-1024

theorem intervalResidue (y : ℤ) (u : Spot) (i : ℕ) (x : ℤ) (age : u.1 < 11) :
    Geometry.same (size i*y+(1024+x)-size (11+i-u.1)*(1024+u.2))
      (x-intervalStart y u i) := by
  have eq : size i*y+(1024+x)-size (11+i-u.1)*(1024+u.2) =
      (x-intervalStart y u i) - size (10-u.1+i)*2049 := by
    rw [show 11+i-u.1 = 10-u.1+i+1 by omega,size_succ,intervalStart]
    ring
  unfold Geometry.same
  rw [eq,Int.sub_emod,Int.mul_emod]
  norm_num

theorem intervalRate (y : ℤ) (u : Spot) (i : ℕ) (x : ℤ) (age : u.1 < 11) :
    exactFollow y u (i,x) =
      (residueCount (11+i-u.1) (x-intervalStart y u i) : ℚ) / 2^(11+i-u.1) := by
  unfold exactFollow
  dsimp only
  rw [residueSame _ (intervalResidue y u i x age)]

#print axioms intervalRate
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
