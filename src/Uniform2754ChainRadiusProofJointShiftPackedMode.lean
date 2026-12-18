import Uniform2754ChainRadiusProofJointShiftModeKernel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable (u b e l R T L : ℕ) (i seen out : Bool) (tag : Fin 4)
theorem modeMatrixSafe (h : modeMatrix u b e l 1 1 L i seen out tag.val < R)
    (k : ℕ) (hk : k ≤ L) :
    modeEval u b k (lanes e l) i seen out tag 1 < R := by
  rw [modeMatrixEq] at h
  simp only [poly,one_pow,mul_one] at h
  exact lt_of_le_of_lt (single_le_sum (f:=fun j => modeEval u b j (lanes e l) i seen out tag 1)
    (fun j _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hk))) h

theorem modeMatrixWord (k s : ℕ) (hk : k ≤ L) (hs : s ≤ k+e+l)
    (t : R^(L+e+l+1) ≤ T) (h : modeMatrix u b e l 1 1 L i seen out tag.val < R) :
    unpack R (unpack T (modeMatrix u b e l R T L i seen out tag.val) k) s =
      modeWord u b k (lanes e l) i seen s out tag := by
  have p := modeMatrixSafe u b e l R L i seen out tag h
  rw [modeMatrixRead _ _ _ _ _ _ _ _ _ _ _ _ hk (lt_of_le_of_lt (Nat.zero_le _) h) t p]
  exact readMode _ _ _ _ _ _ _ _ _ _ (p k hk) (by simp [populationSize,lanes];omega)
#print axioms modeMatrixWord
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
