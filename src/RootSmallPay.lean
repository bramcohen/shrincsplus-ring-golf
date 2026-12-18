import RootMainOne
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
local notation "C" => tapeCount (2^26) A D oth adv q q 8
local notation "M" => marked (2^26) A D oth adv q q 8 (decode F) 8
set_option exponentiation.threshold 10000

theorem leavePay [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (fun i => leave (physical (decode F)) q 8 ((U).out i).1 ((U).out i).2.1
      ((U).out i).2.2.core.early.length) ≤ 16 * PrefixMean.average a (q+8)+1/2^344 := by
  let flag := fun (i : (U).I) k =>
    Xk (physical (decode F)) (((U).out i).1.take q) ((U).out i).2.1 k
  refine (RootGame.mono _ (g:=fun i => 2 * (M) i + (((C).n i).choose 8:ℚ)) ?_).trans ?_
  · intro i
    unfold leave
    split
    next e =>
      have t : 8 < (C).n i := e
      exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (PrefixMean.markPos flag 8 i))
        (by exact_mod_cast Nat.choose_pos t.le)
    next e =>
      exact le_add_of_le_of_nonneg (PrefixMean.markPaid C flag 8 i (le_of_not_gt e))
        (Nat.cast_nonneg _)
  rw [RootGame.add, RootGame.mul]
  refine add_le_add ?_ (PrefixMean.eight C (by omega))
  have m := markedMean a (2^26) A D oth adv q q 8 (decode F) (goodGives F o) (m:=8) le_rfl
  rw [min_self,Nat.cast_ofNat] at m
  rw [show (16:ℚ) = 2*8 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left m (by norm_num)
#print axioms leavePay
end
end Short2755.Primary.RootGame.Counter92
