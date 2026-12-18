import Uniform2753Tail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset Contacts Batch Paths
open Reentry.Paired.Forest.Single.Prefix
open Mixed
noncomputable section
set_option maxRecDepth 40000
set_option exponentiation.threshold 500000
set_option maxHeartbeats 20000000

def scalarFee (k : Fin 3) (i : Fin 28) (amount : ℕ) : ℚ :=
  Late.scale k i * (Load.unitCap k * ((amount:ℚ) /
    ((Event.width k:ℚ)^(i.val+1) * Mixed.Packed.scale (Event.width k) 8 (i.val+1)
      (Ending.Invoice.denominator (i.val+1)))))

def scalarFits (k : Fin 3) (i : Fin 28) (amount : ℕ) :=
  scalarFee k i amount ≤ (Late.PooledRows.tailOffer k i : ℚ)
instance (k : Fin 3) (i : Fin 28) (a : ℕ) : Decidable (scalarFits k i a) := by
  unfold scalarFits
  infer_instance
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
