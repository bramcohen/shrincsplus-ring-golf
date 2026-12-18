import RootPrefixCov
import RootEarlyRaw
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Ycov cov ind ev_const_mul)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
attribute [local irreducible] Offer.pick Offer.attempt Offer.decode Offer.failure Offer.position Scan.gate acceptSplit
variable (F : Frozen) {a : Bad} (o : Ordinary F a)

include o in
theorem acceptance :
    expectedValue (oracleAcc F) (fun b => if b then (1:ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Alt131.acc:ℝ) := by
  rw [oracleAcc,expectedValue_map]
  have e : (fun d => if pass F d then (1:ℝ≥0∞) else 0) =
      fun d => ENNReal.ofReal (now F {} unitPay d : ℝ) := by
    rw [←passUnit]
    funext d
    cases h : pass F d <;> simp [h]
  rw [e,uniformMean]
  · rw [funext (nowEq o (CountCert.clean_empty a) unitPay)]
    simp only [show ({} : Offer.State).rej ≤ 25 by decide,if_true,gated,unitTarget,mul_one]
    apply ENNReal.ofReal_le_ofReal
    apply (Rat.cast_le (K:=ℝ)).mpr
    exact mul_le_of_le_one_right (by decide +kernel)
      ((div_le_one (by decide +kernel : (0:ℚ) < Z)).mpr (by exact_mod_cast (liveMass a).2))
  · rw [←passUnit]
    intro d
    cases h : pass F d <;> simp [h]

def density (a : Bad) (t : List Digest) :=
   (draw a).ev (fun j => PrefixMean.full (cls j) (gather (decode F) j t []))

theorem densityPos (a : Bad) (t : List Digest) : 0 ≤ density F a t :=
  sum_nonneg fun _ _ => mul_nonneg ((draw a).pos _) (PrefixMean.positive _ _)

theorem fresh (oth : ProbComp Bool) (t : List Digest) :
    Ycov (params (2^26) (oracleAcc F) (goodDigest F o) oth) (physical (decode F)) t ≤
      ENNReal.ofReal ((Alt131.acc * density F a t:ℚ):ℝ) := by
  let R := params (2^26) (oracleAcc F) (goodDigest F o) oth
  have eq : cov R (physical (decode F)) t = ENNReal.ofReal (density F a t:ℝ) :=
    covNow R a (decode F) (goodGives F o) t
  have p : (0:ℝ) ≤ (Alt131.acc:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  rw [Rat.cast_mul,ENNReal.ofReal_mul p,mul_comm,←eq]
  refine le_trans ?_ (mul_le_mul' le_rfl (acceptance F o))
  rw [←ev_const_mul]
  unfold Ycov
  apply expectedValue_mono
  intro b
  cases b <;> simp [cov,R,params]
#print axioms fresh
end
end Short2755.Primary.RootGame.Counter92
