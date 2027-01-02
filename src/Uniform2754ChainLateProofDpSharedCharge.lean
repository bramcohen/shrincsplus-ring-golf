import Uniform2754ChainLateProofDpPackedCheck
import Uniform2754ChainLateProofDpTable
import Uniform2754ChainLateProofDpTariff
import Uniform2754ChainLateProofDpSharedTotal
import Uniform2754LateWeightedShareCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
noncomputable section
set_option maxHeartbeats 2400000
section
open Finset Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open _root_.Uniform2754.ProfileFit.Packed
open scoped Classical
theorem packedScale_nn (j : Fin 44) (k : Fin 3) (i : Fin 28) : 0 ≤ packedScale j k i := by
  have hu := Load.capPos k
  unfold packedScale scale Load.commonPrice Load.common leafFactor
  positivity

theorem packedTariff (j : Fin 44) (k : Fin 3) (i : Fin 28)
    (one : degreeScale k.val (j.val+1) = 1) (p : Profile) :
    profileTariff j k i p * Load.unitCap k = packedScale j k i * packedCost j (i.val+1) p := by
  unfold profileTariff packedCost
  dsimp only
  rw [Nat.cast_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro c _
  by_cases h : ordered j c
  · rw [if_pos h]
    unfold ordered at h
    rw [if_pos h, Nat.cast_zero, mul_zero, zero_mul]
  rw [if_neg h]
  unfold ordered at h
  rw [if_neg h, tableSizes_eq, Nat.cast_sum, mul_sum]
  unfold projectedBill
  rw [sum_mul, mul_sum, sum_mul]
  apply sum_congr rfl
  intro m hm
  have hd := (mem_filter.mp hm).2.2
  dsimp only
  rw [tableDegree_eq, Nat.cast_mul, Nat.cast_mul, _root_.Uniform2754.ProfileFit.Packed.spec p _ i.isLt,
    Nat.cast_pow, Nat.cast_ofNat, Profile.quote, one, one_pow, mul_one]
  unfold packedScale
  rw [show (2048:ℚ)^(i.val+1) =
    2048^(degree (span j.val) m) * 2048^(i.val+1-degree (span j.val) m) by
      rw [←pow_add, Nat.add_sub_of_le hd]]
  field_simp

theorem factor_bound {v bot top u h z a b c : ℕ} (bp : 0 < bot)
    (hv : v * bot * 4096^(a+b+c) ≤ top * u^a * h^b * z^c) :
    (v:ℚ) ≤ ((top:ℚ)/bot) * ((u:ℚ)/4096)^a * ((h:ℚ)/4096)^b * ((z:ℚ)/4096)^c := by
  have cast : (v:ℚ) * bot * 4096^(a+b+c) ≤ (top:ℚ) * u^a * h^b * z^c := by
    exact_mod_cast hv
  rw [pow_add,pow_add] at cast
  rw [div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    le_div_iff₀ (by positivity)]
  simpa only [mul_assoc] using cast

theorem packedEnvelope {j : Fin 44} {k : Fin 3} {i : Fin 28} {u h z top bot cap ticks : ℕ}
    (ck : packedReceipt j k i u h z top bot cap ticks = true) :
    (∀ p ∈ LateCount.Full.grid (i.val+1), p.high+p.mid ≤ p.recent →
      profileTariff j k i p * Load.unitCap k ≤ packedPrice j k i top bot *
        ((u:ℚ)/4096)^p.recent * ((h:ℚ)/4096)^p.high * ((z:ℚ)/4096)^p.mid) ∧
    packedPrice j k i top bot * ((cap:ℚ)/2^256) ≤ (ticks:ℚ) := by
  simp only [packedReceipt, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨test,bp⟩,one⟩,pay⟩ := ck
  refine ⟨?_,pay⟩
  intro p hp valid
  rw [packedTariff j k i one]
  unfold packedPrice
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [mul_assoc] using factor_bound bp (packedTest_spec test hp valid))
    (packedScale_nn j k i)

#print axioms packedEnvelope
end

open Reentry.Uniform2754.HighSource
open LateCount.Full.Alive.Prefix.Exact.Weighted.Fast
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
