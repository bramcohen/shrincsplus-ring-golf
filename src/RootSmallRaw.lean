import RootSmallMean
import RootSmallPay
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
variable {Msg : Type} [DecidableEq Msg] (F : Frozen) {a : Bad} (o : Ordinary F a)
    (oth : ProbComp Bool) (adv : Adv Salt Msg Digest) (q L N : ℕ)
local notation "A" => oracleAcc F
local notation "D" => goodDigest F o
local notation "R" => params (2^26) A D oth
local notation "U" => tapeSample (2^26) A D oth adv q q 8
set_option exponentiation.threshold 10000
theorem shortRaw [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (rawOn F o oth adv q q 8) ≤
      q * Alt131.c + 20 * PrefixMean.average a (q+8)+1/2^344 := by
  let f := fun (i : (U).I) => density F a (((U).out i).1 ++ ((U).out i).2.1)
  let g := fun (i : (U).I) => leave (physical (decode F)) q 8 ((U).out i).1
    ((U).out i).2.1 ((U).out i).2.2.core.early.length
  refine (RootGame.mono _ (g:=fun i => q*Alt131.c + 4*f i + g i) ?_).trans ?_
  · intro i
    let t := ((U).out i).1 ++ ((U).out i).2.1
    obtain ⟨l,b⟩ := rateBounds F a t
    refine add_le_add (show 1-(1-rateAt F a t)^q ≤ q*Alt131.c + 4*f i from ?_) (le_refl (g i))
    have u : (q:ℚ)*Alt131.acc ≤ 4 := by
      have h' : (q:ℚ) ≤ 380688 := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right h' (by decide +kernel : 0 ≤ Alt131.acc)).trans
        (by decide +kernel)
    have pos := densityPos F a t
    have v : rateAt F a t ≤ Alt131.c + Alt131.acc * density F a t :=
      max_le (le_add_of_nonneg_right (mul_nonneg (by decide +kernel) pos))
        (le_add_of_nonneg_left (by decide +kernel))
    apply (PrefixMean.bounds l b q).2.1.trans
    apply (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg q)).trans
    rw [mul_add,←mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right u pos)
  rw [RootGame.add,RootGame.add,RootGame.const,RootGame.mul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (densityMean F o oth adv q q 8) (by norm_num))) (leavePay F o oth adv q h)).trans_eq ?_
  ring
#print axioms shortRaw
end
end Short2755.Primary.RootGame.Counter92
