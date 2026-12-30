import RetainCached2752
import RetainProductsProof2752
import Uniform2754RimArithmeticDefPack
import Uniform2754ChainRadiusProofJointLanePolynomial

/-! SourceLean2752.md, Wide Walk rows without basis emissions. -/
namespace RetainPacked2752.WideRow
open Finset Polynomial RetainBatch2752
open Products (add_eq)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
  (packed_digit)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty.LatePair.Joint
  (seriesTo seriesToCoeff)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16000

def capacity (n c : ℕ) (V : Vec) := add V (n+1) * ((c+1)*2^1363)
def stride (n c : ℕ) (V : Vec) := 512 * up 512 ((capacity n c V).log2 + 1)

def widenRow (c b W : ℕ) := add (fun s => read 1363 s W <<< (b*s)) (c+1)

def collected (n c : ℕ) (V W : Vec) :=
  let b := stride n c V
  add (fun e => pay (V e) (widenRow c b (W e))) (n+1)

noncomputable section
def wordPoly (n c : ℕ) (V W : Vec) :=
  ∑ e ∈ range (n+1), C (V e) * seriesTo c (fun s => read 1363 s (W e))

theorem word_bound (n c : ℕ) (V W : Vec) :
    (wordPoly n c V W).eval 1 < 2^(stride n c V) := by
  have hb : capacity n c V < 2^(stride n c V) :=
    lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (up_le 512 _ (by decide)))
  refine lt_of_le_of_lt ?_ hb
  simp only [wordPoly, seriesTo, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one, capacity, add_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ ?_
  calc
    _ ≤ ∑ _s ∈ range (c+1), (2:ℕ)^1363 :=
      Finset.sum_le_sum fun s _ => Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
    _ = _ := by simp

theorem word_eval (n c b : ℕ) (V W : Vec) (hb : b = stride n c V) :
    (wordPoly n c V W).eval (2^b) = collected n c V W := by
  subst b
  simp only [wordPoly, seriesTo, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    collected, widenRow, add_eq, Nat.shiftLeft_eq, pow_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : V e = 0 <;> simp [pay, h]

theorem read_collected (n c : ℕ) (V W : Vec) (s : ℕ) (hs : s ≤ c) :
    read (stride n c V) s (collected n c V W) =
      ∑ e ∈ range (n+1), V e * read 1363 s (W e) := by
  have h := packed_digit s _ _ (word_bound n c V W)
  rw [word_eval n c _ V W rfl] at h
  simp only [wordPoly, finsetSum_coeff, coeff_C_mul, seriesToCoeff c _ s hs, ← pow_mul] at h
  rw [read, Nat.shiftRight_eq_div_pow]
  exact h

#print axioms word_bound
#print axioms word_eval
#print axioms read_collected
end
end RetainPacked2752.WideRow
