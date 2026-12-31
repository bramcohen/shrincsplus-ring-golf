import Alias29ExternalWideOmit
import WeakRate
namespace Short2755.Primary.RootGame.Alias29.External.Wide
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest ShrincsGolfCandidate.CodeW
open Batch Distinct
open CellChoice.Build
open _root_.Short2755.Primary.Grid.Join.Measure
variable (a : SetData)
theorem ups (j : Place) : (law a).wt j ≤ 36/Second.Zw := by
  by_cases h : j ∈ a.s
  · exact (weights a j h).2.2.1
  change ((if j ∈ a.s then _root_.Alias29.rawMass j else 0:ℕ):ℚ)/size a.s ≤ _
  rw [if_neg h,Nat.cast_zero,zero_div]
  decide +kernel

theorem monotoneMean : Monotone (mean a) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold mean Law.ev
  apply sum_le_sum
  intro j _
  have hp := (law a).pos j
  have up := (ups a j).trans (by decide +kernel : (36:ℚ)/Second.Zw ≤ 1)
  apply mul_le_mul_of_nonneg_left _ hp
  have m := PrefixMean.rises hp up (monotone_nat_of_le_succ (full_inc (Census.tier j))) n 0
  dsimp only
  rw [single]
  linarith only [mul_le_mul_of_nonneg_left m hp]

theorem thin (m n : ℕ) (le : m ≤ n) (ub : n ≤ Weak.Nmax) :
    n * mean a m ≤ m * 17 * mean a n := by
  unfold mean Law.ev
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  let p := (law a).wt j
  dsimp only
  rw [mul_left_comm _ ((law a).wt j),mul_left_comm ((m:ℚ)*17) ((law a).wt j)]
  by_cases h : p = 0
  · rw [show (law a).wt j = 0 from h,zero_mul,zero_mul]
  have hp : 0 < p := lt_of_le_of_ne ((law a).pos j) (Ne.symm h)
  have hu : p ≤ 1 := (ups a j).trans (by decide +kernel)
  have factor : 1 + (n:ℚ)*p ≤ 17 := by
    refine le_trans (b:=1 + (Weak.Nmax:ℚ)*(36/Second.Zw)) ?_ (by decide +kernel)
    exact add_le_add le_rfl (mul_le_mul (by exact_mod_cast ub) (ups a j) hp.le (by positivity))
  have nn := (Weak.unit _ (valid (Census.tier j)) hp.le hu n 0).1
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (PrefixMean.thin hu (full_zero _) (monotone_nat_of_le_succ (full_inc _)) hp le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factor (by positivity)) nn)

def Base := ∃ u : Key, u.m = Search.bare ∧ average u Weak.Nmax ≤ 1/2/Grid.Join.Measure.scale
theorem atMax (base : Base) : mean a Weak.Nmax ≤ Weak.cap := by
  obtain ⟨u,clean,h⟩ := base
  exact (Wide.compare a u clean _ le_rfl).trans (add_le_add
    (mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans Weak.ratioOne) _)) le_rfl)

theorem numeric (base : Base) (n : ℕ) (hn : n ≤ Weak.Nmax) :
    Alt131.c + Alt131.acc * mean a n ≤ 28637/10000/2^127 :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((monotoneMean a hn).trans (atMax a base)) (by decide +kernel : 0 ≤ Alt131.acc))).trans Weak.numeric

theorem under (base : Base) (m : ℕ) (hm : m ≤ Weak.Nmax) :
    mean a m ≤ m * 17 * Weak.cap / Weak.Nmax :=
  (le_div_iff₀' (by decide +kernel : 0 < (Weak.Nmax:ℚ))).mpr
    ((thin a m _ hm le_rfl).trans (mul_le_mul_of_nonneg_left (atMax a base) (by positivity)))

#print axioms under
end
end Short2755.Primary.RootGame.Alias29.External.Wide

-- rss41004
