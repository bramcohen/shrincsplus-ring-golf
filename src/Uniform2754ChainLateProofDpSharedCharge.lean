import Uniform2754ChainLateProofDpPackedTariff
import Uniform2754LateWeightedShareCensus
import Uniform2754ChainLateProofDpSharedTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Reentry.Uniform2754.HighSource
open LateCount.Full.Alive.Prefix.Exact.Weighted.Fast
noncomputable section
set_option maxHeartbeats 2400000

theorem factor_floor {a : ℕ} (ha : 4096 ≤ a) :
    1 ≤ ((F.ofN a).divN 4096).val := by
  rw [F.val_divN, F.val_ofN, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast ha

theorem sharedCharge {j : Fin 44} {k : Fin 3} {i : Fin 28} {u h z top bot cap ticks : ℕ}
    (lo : 12 ≤ j.val) (hu : 4096 ≤ u) (hh : 4096 ≤ h) (hz : 4096 ≤ z)
    (ck : packedReceipt j k i u h z top bot cap ticks = true)
    (row : Shared (Factors.ofNum u h z) ⟨Event.width k,i.val+1,j.val⟩ cap) :
    censusCharge j k i ≤ ticks := by
  obtain ⟨env,pay⟩ := packedEnvelope ck
  refine le_trans ?_ pay
  refine Shared.census_sum k (Nat.succ_pos i.val) j.isLt lo row
    (LateCount.Full.grid (i.val+1)) (profileTariff j k i) (fun p _ => tariff_nn j k i p)
    (packedPrice j k i top bot) ?_ ?_
  · exact ⟨mul_nonneg (packedScale_nn j k i) (by positivity : (0:ℚ) ≤ (top:ℚ)/bot),
      factor_floor hu, factor_floor hh, factor_floor hz⟩
  · simpa only [Factors.ofNum,F.val_divN,F.val_ofN,Nat.cast_ofNat] using env

def checkedPayment (j : Fin 44) (k : Fin 3) (i : Fin 28) (u h z top bot ticks : ℕ)
    {cap : ℕ} (row : Shared (Factors.ofNum u h z) ⟨Event.width k,i.val+1,j.val⟩ cap)
    (bounds : 12 ≤ j.val ∧ 4096 ≤ u ∧ 4096 ≤ h ∧ 4096 ≤ z)
    (ck : packedReceipt j k i u h z top bot cap ticks = true) : SharedCharge :=
  ⟨j, k, i, ticks, sharedCharge bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 ck row⟩

#print axioms sharedCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
