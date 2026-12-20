import Uniform2754IncompletePrefixBonus
import Uniform2754IncompletePrefixPresent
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
variable {u : Stem q} {h : ℕ} {z : Bucket q × Ticket}

structure Tilt (q t h : ℕ) (g : ℤ) where
  base : ℚ
  scale : ℚ≥0
  positive : 1 ≤ base
  normal : 1 ≤ (scale : ℚ) * base^((g*size h).toNat - residual q (t+11) h (g*size h).toNat)

def Tilt.pay {g : ℤ} (v : Tilt q t h g) (b : Finset Spot) : ℚ≥0 :=
  ⟨(v.scale : ℚ) * OrbitLimits.factor v.base g h b,
    mul_nonneg (by positivity) (factorNN v.positive _ _ _)⟩

theorem indicator (ok : u.here k z) (v : Tilt q t h u.g) (lo : 4 ≤ q) (hi : q ≤ 28)
    (roots : Many.roots u.f (Event.tapes k z.1) (t+11) (46-(t+11)) u.g) (pos : 0 < u.g)
    (time : t+11+h ≤ 46) (sites : u.g*size h ≤ 1024)
    (check : t+11+h < 46 → ResidualCheck q (t+11) h (u.g*size h).toNat) :
    1 ≤ ∑ b ∈ (slotsHere u.g h).powerset, ∑ a : ↥b ↪ Fin q,
      (v.pay b : ℚ) * Masks.ind ((u.box a (v.pay b)).hits k t z) := by
  have bound := bonus v.positive lo hi (by omega) roots pos time sites check
  refine v.normal.trans ((mul_le_mul_of_nonneg_left bound v.scale.property).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [←mul_assoc]
  exact present ok b (v.pay b)

#print axioms indicator
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
