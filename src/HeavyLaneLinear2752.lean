import HeavyJointPrices2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open Fourth.Batch40 JointPrice

theorem linear (f : ℕ → ℕ → ℚ) (a b : ℚ) (xs : List Lane) (c r : ℕ) :
    applyLanes id (Fourth.carried f a b) xs c r =
      a * applyLanes id f xs c r + b * applyLanes id f xs (c+1) r := by
  induction xs generalizing c r with
  | nil => rfl
  | cons x xs ih =>
    simp only [applyLanes,ih]
    ring

def off40 (p : Fin 44) (d : ℕ) :=
  ∑ g ∈ templates (span p.val) d, offFee p (generation g)
def carry40 (p : Fin 44) (d : ℕ) :=
  ∑ g ∈ templates (span p.val) d, carryPrice p (generation g)
def off44 (p : Fin 44) (d : ℕ) :=
  ∑ g ∈ templates (span p.val) d, sizeFactor g.length
def carry44 (p : Fin 44) (d : ℕ) :=
  ∑ g ∈ templates (span p.val) d, sizeFactor g.length * endRate p (generation g)

theorem factor40 (p : Fin 44) (n d : ℕ) (z : Key) :
    price40 p n d z =
      let xs := group40 p.val n z.2.recent z.1
      z.2.coeff n d * (off40 p d * applyLanes id Coins.Forty.due xs 0 0 +
        carry40 p d * applyLanes id Coins.Forty.due xs 1 0) := by
  simp only [price40,Fourth.ending,linear,off40,carry40,sum_mul,sum_add_distrib]

theorem factor44 (p : Fin 44) (n d : ℕ) (z : Key) :
    price44 p n d z =
      let xs := group44 p.val n z.2.recent z.1
      z.2.coeff n d * (off44 p d * applyLanes id Close.countPay xs 0 0 +
        carry44 p d * applyLanes id Close.countPay xs 1 0) := by
  simp only [price44,Close.ending,linear,off44,carry44,sum_mul,mul_add,
    sum_add_distrib,one_mul,mul_assoc]

#print axioms linear
#print axioms factor40
#print axioms factor44
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
