import Uniform2754ChainLateProofDpPackedTariff
import Uniform2754LateWeightedShareCensus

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

#print axioms sharedCharge

theorem sharedChargeLe {j : Fin 44} {k : Fin 3} {i : Fin 28} {u h z top bot cap cap' ticks : ℕ}
    (lo : 12 ≤ j.val) (hu : 4096 ≤ u) (hh : 4096 ≤ h) (hz : 4096 ≤ z)
    (hcap : cap ≤ cap')
    (ck : packedReceipt j k i u h z top bot cap' ticks = true)
    (row : Shared (Factors.ofNum u h z) ⟨Event.width k,i.val+1,j.val⟩ cap) :
    censusCharge j k i ≤ ticks := by
  obtain ⟨env,pay⟩ := packedEnvelope ck
  have hnn : 0 ≤ packedPrice j k i top bot := by
    unfold packedPrice
    exact mul_nonneg (packedScale_nn j k i) (by positivity)
  have hcap' : (cap : ℚ) / 2^256 ≤ (cap' : ℚ) / 2^256 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hcap) (by positivity)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hcap' hnn) pay)
  refine Shared.census_sum k (Nat.succ_pos i.val) j.isLt lo row
    (LateCount.Full.grid (i.val+1)) (profileTariff j k i) (fun p _ => tariff_nn j k i p)
    (packedPrice j k i top bot) ?_ ?_
  · exact ⟨hnn, factor_floor hu, factor_floor hh, factor_floor hz⟩
  · simpa only [Factors.ofNum,F.val_divN,F.val_ofN,Nat.cast_ofNat] using env

#print axioms sharedChargeLe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
