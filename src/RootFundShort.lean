import RootFundCore
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount sharedScan observe goodDigest goodGives Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind detGame detBad)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

theorem shortPrice (q : ℕ) (hq : 1 ≤ q) (hu : q ≤ 380688) (a : Bad)
    (h : PrefixMean.average a (2^40+tightG.cap) ≤ 1/2/scale) :
    q * Alt131.c + 20 * PrefixMean.average a (q+8)+1/2^344 ≤ (q:ℚ)*(99/100/2^127) := by
  have s := scale_pos
  have t := PrefixMean.folded a (q+8) (2^40+1024) (by omega) (by omega)
  have m : (q:ℚ)+8 ≤ 9*q := by
    have b : (1:ℚ) ≤ q := by exact_mod_cast hq
    linarith
  change PrefixMean.average a (2^40+1024) ≤ 1/2/scale at h
  have v : (2^40+1024:ℚ) * PrefixMean.average a (q+8) ≤ 9*q*16*(1/2/scale) := by
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] at t
    exact t.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (by norm_num)) (by positivity)))
  have k : Alt131.c + 20*(9*16*(1/2/scale)/(2^40+1024))+1/2^344 ≤ (99/100/2^127 : ℚ) :=
    by decide +kernel
  have m' : (1:ℚ) ≤ q := by exact_mod_cast hq
  linarith only [v,mul_le_mul_of_nonneg_left k (Nat.cast_nonneg q),m']

theorem loadShort (q : ℕ) (h : 100 ≤ q) :
    Prefix.loaded q (q*(99/100/2^127)) ≤ q*(1/2^127) := by
  let r := Primary.allowance * (biasFactor * (tier*(99/100/2^127) + half131))
  have pos : 0 ≤ 1/2^127-r := by decide +kernel
  have cost : Prefix.loaded 100 (100*(99/100/2^127)) ≤ 100*(1/2^127) := by decide +kernel
  have t : (100:ℚ) ≤ q := by exact_mod_cast h
  have e := mul_nonneg (sub_nonneg.mpr t) pos
  unfold Prefix.loaded combined131 at cost ⊢
  dsimp only [r] at e
  push_cast at cost
  linarith only [cost,e]

#print axioms shortPrice
#print axioms loadShort
end
end Short2755.Primary.RootGame.CellChoice.Build
