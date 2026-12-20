import Uniform2754IncompletePrefixCover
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

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open OrbitLimits
variable {g : ℤ} {h : ℕ} {z : Spot}

def edgeBit (g : ℤ) (z : Spot) : ℕ :=
  if z.2 = 0 ∨ z.2 = g*size z.1 then 1 else 0

theorem footprint (m : z ∈ slotsHere g h) :
    slotWeight g h z = 2^(h-z.1-edgeBit g z) := by
  have lo := ((slotsMem z).mp m).1
  have cast (n : ℕ) : (size n).toNat = 2^n := by
    rw [show size n = ((2^n:ℕ):ℤ) by simp [size],Int.toNat_natCast]
  unfold slotWeight edgeBit
  rw [cast]
  split
  · simp
  conv_rhs => rw [Nat.sub_zero,show h-z.1 = h-z.1-1+1 by omega,pow_succ']

#print axioms footprint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
