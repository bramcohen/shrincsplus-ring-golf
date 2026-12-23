import RootSmallRaw
import RootMainDetachedAt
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
/-! UNTESTED. The small-q branch (`densityMean`, `leavePay`, `shortRaw`) with the tape length `T` of `params`,
`tapeSample` and `tapeCount` as a parameter. The proofs use only the T-generic `blindTapeLaw`, `covNow`, `covMean`,
`markedMean` and `rawOnT`; at `T = 2^26` these are the originals. -/

variable {Msg : Type} [DecidableEq Msg] (F : Frozen) {a : Bad} (o : Ordinary F a)
    (oth : ProbComp Bool) (adv : Adv Salt Msg Digest) (q L N : ℕ) (T : ℕ)
local notation "A" => oracleAcc F
local notation "D" => goodDigest F o
local notation "R" => params T A D oth
local notation "U" => tapeSample T A D oth adv q L N
local notation "V" => tapeSample T A D oth adv q q 8
local notation "C" => tapeCount T A D oth adv q q 8
local notation "M" => marked T A D oth adv q q 8 (decode F) 8
open CountCert
set_option exponentiation.threshold 10000

/-- UNTESTED. `densityMean` at tape length `T`. -/
theorem densityMeanT [Fintype Msg] :
    (U).law.ev (fun i => density F a (((U).out i).1 ++ ((U).out i).2.1)) ≤
      PrefixMean.average a (L+N) := by
  have h := blindTapeLaw T A D oth adv q L N (density F a) (densityPos F a)
  have e (t : List Digest) : cov R (physical (decode F)) t =
      ENNReal.ofReal (density F a t : ℝ) := covNow R a (decode F) (goodGives F o) t
  have eq := (h.trans (ev_cat R L N (fun t => ENNReal.ofReal (density F a t : ℝ)))).trans
    (show expectedValue (sampleList (R).dist (L+N)) (fun t => ENNReal.ofReal (density F a t : ℝ)) =
      ENNReal.ofReal (PrefixMean.average a (L+N) : ℝ) by
      rw [←funext e,covMean R a (decode F) (goodGives F o)])
  exact (Rat.cast_le (K:=ℝ)).mp ((ENNReal.ofReal_le_ofReal_iff
    (Rat.cast_nonneg.mpr (averageNN a (L+N)))).mp eq.le)

/-- UNTESTED. `leavePay` at tape length `T`. -/
theorem leavePayT [Fintype Msg] (h : q ≤ 380688) :
    (V).law.ev (fun i => leave (physical (decode F)) q 8 ((V).out i).1 ((V).out i).2.1
      ((V).out i).2.2.core.early.length) ≤ 16 * PrefixMean.average a (q+8)+1/2^344 := by
  let flag := fun (i : (V).I) k =>
    Xk (physical (decode F)) (((V).out i).1.take q) ((V).out i).2.1 k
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
  have m := markedMean a T A D oth adv q q 8 (decode F) (goodGives F o) (m:=8) le_rfl
  rw [min_self,Nat.cast_ofNat] at m
  rw [show (16:ℚ) = 2*8 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left m (by norm_num)

/-- UNTESTED. `shortRaw` at tape length `T`. -/
theorem shortRawT [Fintype Msg] (h : q ≤ 380688) :
    (V).law.ev (rawOnT F o oth adv q q 8 T) ≤
      q * Alt131.c + 20 * PrefixMean.average a (q+8)+1/2^344 := by
  let f := fun (i : (V).I) => density F a (((V).out i).1 ++ ((V).out i).2.1)
  let g := fun (i : (V).I) => leave (physical (decode F)) q 8 ((V).out i).1
    ((V).out i).2.1 ((V).out i).2.2.core.early.length
  refine (RootGame.mono _ (g:=fun i => q*Alt131.c + 4*f i + g i) ?_).trans ?_
  · intro i
    let t := ((V).out i).1 ++ ((V).out i).2.1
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
    (densityMeanT F o oth adv q q 8 T) (by norm_num))) (leavePayT F o oth adv q T h)).trans_eq ?_
  ring
#print axioms densityMeanT
#print axioms leavePayT
#print axioms shortRawT
end
end Short2755.Primary.RootGame.Counter92
