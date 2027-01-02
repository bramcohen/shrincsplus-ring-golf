import Uniform2754ChainLateProofDpPackedTariff
import Uniform2754ChainLateProofDpSharedTotal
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

def envSideCond (j : Fin 44) (k : Fin 3) (i : Fin 28) (n m : ℕ) (tr : ETree) (cap ticks : ℕ) : Bool :=
  let r := tr.get 5 m
  decide (m < n) && decide (r.1 = i.val) && decide (12 ≤ j.val) &&
    decide (4096 ≤ r.2.1) && decide (4096 ≤ r.2.2.1) && decide (4096 ≤ r.2.2.2.1) &&
    decide (degreeScale k.val (j.val + 1) = 1) &&
    decide (packedPrice j k i r.2.2.2.2.1 r.2.2.2.2.2 * ((cap : ℚ) / 2^256) ≤ (ticks : ℚ))

theorem charge_of_env {j : Fin 44} {k : Fin 3} {n : ℕ} {tr : ETree}
    (ok : checkEnv j n tr = true) (i : Fin 28) (m ticks : ℕ) {cap : ℕ}
    (row : Shared (Factors.ofNum (tr.get 5 m).2.1 (tr.get 5 m).2.2.1 (tr.get 5 m).2.2.2.1)
      ⟨Event.width k, i.val + 1, j.val⟩ cap)
    (sc : envSideCond j k i n m tr cap ticks = true) :
    censusCharge j k i ≤ ticks := by
  simp only [envSideCond, Bool.and_eq_true, decide_eq_true_eq] at sc
  rcases sc with ⟨⟨⟨⟨⟨⟨⟨hm, hi⟩, hlo⟩, hu⟩, hh⟩, hz⟩, hone⟩, hpay⟩
  obtain ⟨htest, hbot⟩ := checkEnv_get ok hm
  rw [hi] at htest
  have hrec : packedReceipt j k i (tr.get 5 m).2.1 (tr.get 5 m).2.2.1 (tr.get 5 m).2.2.2.1
      (tr.get 5 m).2.2.2.2.1 (tr.get 5 m).2.2.2.2.2 cap ticks = true := by
    simp only [packedReceipt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨htest, hbot⟩, hone⟩, hpay⟩
  exact sharedCharge hlo hu hh hz hrec row

def mkEC {j : Fin 44} (k : Fin 3) {n : ℕ} {tr : ETree}
    (ok : checkEnv j n tr = true) (i : Fin 28) (m ticks : ℕ) {cap : ℕ}
    (row : Shared (Factors.ofNum (tr.get 5 m).2.1 (tr.get 5 m).2.2.1 (tr.get 5 m).2.2.2.1)
      ⟨Event.width k, i.val + 1, j.val⟩ cap)
    (sc : envSideCond j k i n m tr cap ticks = true := by decide +kernel) :
    SharedCharge :=
  ⟨j, k, i, ticks, charge_of_env ok i m ticks row sc⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
