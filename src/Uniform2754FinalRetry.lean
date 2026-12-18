import Uniform2754FinalScan
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
variable {f : Failures} (h : usable f) (t : Carry)
theorem nonnegative (n : ℕ) (s : Cache) (k : ℕ) : 0 ≤ prob h t n s k := by
  unfold prob
  induction n generalizing s k with
  | zero => rw [scan]
  | succ n ih =>
    cases k with
    | zero => rw [scan]
    | succ k =>
      rw [scan]
      apply umean_nonneg
      intro x
      split
      · norm_num
      · exact add_nonneg le_rfl (ih _ _)

theorem lower (n : ℕ) (s : Cache) (k r : ℕ) (hk : r+s.1.card ≤ k) :
    1-allowance n r ≤ prob h t n s k := by
  induction n generalizing s k r with
  | zero =>
    refine le_trans ?_ (nonnegative _ _ _ _ _)
    rw [allowance,pow_zero]
    exact sub_nonpos.mpr (le_add_of_nonneg_right (pow_nonneg (by decide +kernel : 0 ≤ tilt) _))
  | succ n ih =>
    cases r with
    | zero =>
      refine le_trans ?_ (nonnegative _ _ _ _ _)
      rw [allowance,pow_zero]
      exact sub_nonpos.mpr (le_add_of_nonneg_left
        (pow_nonneg (by decide +kernel : 0 ≤ RetryBudget.R) _))
    | succ r =>
      cases k with
      | zero => omega
      | succ k =>
        let a := 1-allowance n (r+1)
        let b := 1-allowance n r
        have ba : b ≤ a := by
          unfold b a allowance
          exact sub_le_sub_left (add_le_add le_rfl
            (pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) (Nat.le_succ _))) _
        unfold prob
        rw [scan]
        refine le_trans (b:=umean Answer fun x =>
          (a + (b-a)*(if miss h t x then 1 else 0)) +
            (1-a)*(if good (data h) t x then 1 else 0)) ?_ ?_
        · rw [umean_add,umean_add,umean_const,umean_mul_left,umean_mul_left,missMean,freq_eq]
          exact step h n r
        apply umean_mono
        intro x
        have p := point h t n s k x
        dsimp only at p
        by_cases g : good (data h) t x
        · simp only [if_pos g]
          split <;> linarith only [ba]
        simp only [if_neg g,mul_zero,add_zero,zero_add]
        split
        next m =>
          rw [mul_one,add_sub_cancel]
          simp only [m,Bool.toNat_true] at p
          have z : r + (next h t s k x).1.1.card ≤ (next h t s k x).2 := by
            by_cases y : r=0
            · have e : (next h t s k x).1.1.card ≤ s.1.card ∧ k ≤ (next h t s k x).2 := by
                unfold next
                dsimp only
                split_ifs <;> simp [card_erase_le]
              omega
            omega
          exact ih _ _ _ z
        next m =>
          rw [mul_zero,add_zero]
          simp only [Bool.eq_false_iff.mpr m,Bool.toNat_false] at p
          exact ih _ _ (r+1) (by omega)
def tries := prob h t (2^26) (f.top,∅) 26
theorem once : 1 - tries h t ≤ 1/2^272 := by
  have l := lower h t (2^26) (f.top,∅) 26 21 (by
    have := h.2.2.2;dsimp;omega)
  refine (sub_le_comm.mp l).trans ?_
  rw [allowance]
  have r : RetryBudget.R^(2^26) ≤ 1/2^389 :=
    (le_add_of_nonneg_right (pow_nonneg
      (by decide +kernel : 0 ≤ RetryBudget.D) 26)).trans RetryBudget.perRequest
  exact (add_le_add r le_rfl).trans (by decide +kernel)

theorem repeated (n : ℕ) (hn : n ≤ 2^41) :
    1-(tries h t)^n ≤ 1/2^231 := by
  have hp : 0 ≤ tries h t := nonnegative _ _ _ _ _
  have b := one_add_mul_le_pow (show -2 ≤ tries h t-1 by linarith only [hp]) n
  rw [show 1+(tries h t-1) = tries h t by ring] at b
  have z : (n : ℚ) ≤ 2^41 := by exact_mod_cast hn
  have c := mul_le_mul_of_nonneg_left (once h t) (Nat.cast_nonneg (α := ℚ) n)
  linarith only [z,c,b]
#print axioms repeated
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
