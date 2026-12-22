import Uniform2754LateIncompleteMapped
import Uniform2754LateIncompleteTariff
import Uniform2754LateIncompleteAmount
import Uniform2753FromInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
open Packed
noncomputable section

/-- Only the mapped tariff is needed at the interface to the recurrence. -/
def RootBound : Prop :=
  ∀ n u c : ℕ, Width u → 7 ≤ n → n ≤ 28 → c < 2 →
    (rootCharge u n 8 (fun _ _ _ _ => n+1)
      (page 8 n u (library 28 8 c)
        (finePage n (32+c) (tariff n u c)) (poolPage n (32+c) (tariff n u c))) : ℚ) /
      ((u:ℚ)^n * Packed.scale u 8 n (2^192)) ≤ ((_root_.Uniform2754.LateProduct.price n u c : ℚ) + 1) / 2^192

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

set_option Elab.async false

/-- Check the quoted caps against the two peak degrees as well as the upper bounds. -/
theorem capTight :
    openCap 32 - 1 < fullEnvelope 32 (amount 0) 8 * 134^8 ∧
    openCap 33 - 1 < fullEnvelope 33 (amount 1) 10 * 134^10 := by
  constructor <;> decide +kernel

#print axioms capTight

theorem amountPaid (h : RootBound) {c : ℕ} (hc : c < 2) (x : Cell)
    (hx : x ∈ upperCells) : DirectOpen x (32+c) (amount c x) := by
  have lo : 7 ≤ x.2.val+1 := (mem_filter.mp (mem_product.mp hx).2).2
  have hi : x.2.val+1 ≤ 28 := x.2.isLt
  refine fromInitial x 8 c (by omega) (by change 32 ≤ 32+c; omega)
    (by change 32+c < 34; omega) (Census.grouped 8 false)
    (degreePrice (x.2.val+1) (Event.width x.1) c) (amount c x) ?_ ?_ (fun _ _ => le_rfl)
  · intro d _
    refine mul_nonneg (Load.capPos _) ?_
    unfold degreePrice
    positivity
  intro d hd
  have hv := factorPositive x.1 hc lo hi hd
  have first := mappedStart x.1 hc hi hd
    (_root_.Uniform2754.LateProduct.V (x.2.val+1) (Event.width x.1) c) hv
  have root := h (x.2.val+1) (Event.width x.1) c (widthOK x.1) lo hi hc
  unfold Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts.tariff at root
  have second := div_le_div_of_nonneg_right root
    (show 0 ≤ (_root_.Uniform2754.LateProduct.V (x.2.val+1) (Event.width x.1) c d : ℚ) /
      65536 by positivity)
  unfold degreePrice
  exact first.trans second

#print axioms amountPaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
