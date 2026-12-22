import Uniform2754IncompleteSideUnits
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
namespace Stem.Layout

namespace Backward

theorem naturalRatio {x : ℚ} (hx : 0 ≤ x) :
    x = (x.num.toNat : ℚ)/x.den := by
  have hd : (0:ℚ) < x.den := by exact_mod_cast Nat.pos_of_ne_zero x.den_nz
  have eq : (x.num:ℚ) = x*x.den := (div_eq_iff hd.ne').mp (Rat.num_div_den x)
  have nn : 0 ≤ x.num := by
    have h : 0 ≤ (x.num : ℚ) := eq.symm ▸ mul_nonneg hx hd.le
    exact_mod_cast h
  have cast : (x.num.toNat : ℚ) = x.num := by exact_mod_cast Int.toNat_of_nonneg nn
  rw [cast,Rat.num_div_den]

theorem numeratorPositive {x : ℚ} (hx : 0 < x) : 0 < x.num.toNat := by
  apply Nat.pos_of_ne_zero
  intro z
  have eq := naturalRatio hx.le
  rw [z,Nat.cast_zero,zero_div] at eq
  exact hx.ne' eq

#print axioms numeratorPositive
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
