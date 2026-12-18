import Alias29ColumnVisible
namespace Alias29.TableRun
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 1800
variable {A B : Type} (p : ProbComp (A × B)) (f : A → B → ℝ≥0∞)
def mass (x : A) := ∑' y : B, Pr[= (x,y) | p]
def weighted (x : A) := ∑' y : B, Pr[= (x,y) | p] * f x y
def compress (x : A) := weighted p f x / mass p x
theorem mass_bound (x : A) : mass p x ≤ 1 := by
  have e : (∑' a, mass p a) = 1 := by
    have t : expectedValue p (fun _ => (1:ℝ≥0∞)) = 1 := expectedValue_const (by simp) _
    simpa only [expectedValue_def,mul_one,ENNReal.tsum_prod',mass] using t
  exact (ENNReal.le_tsum (f:=mass p) x).trans e.le

variable (small : ∀ x y, f x y ≤ 1)
include small in
theorem weighted_le (x : A) : weighted p f x ≤ mass p x := by
  apply ENNReal.tsum_le_tsum
  intro y
  exact mul_le_of_le_one_right (by simp) (small x y)
include small in
theorem compress_le (x : A) : compress p f x ≤ 1 :=
  (ENNReal.div_le_div_right (weighted_le p f small x) _).trans ENNReal.div_self_le_one

include small in
theorem compress_ev (win : A → Prop) :
    expectedValue p (fun z => if win z.1 then 1 else f z.1 z.2) =
    expectedValue p (fun z => if win z.1 then 1 else compress p f z.1) := by
  simp only [expectedValue_def,ENNReal.tsum_prod']
  apply tsum_congr
  intro x
  by_cases e : win x
  · simp only [e,if_true]
  simp only [e,if_false,ENNReal.tsum_mul_right]
  change weighted p f x = mass p x * (weighted p f x / mass p x)
  exact (ENNReal.mul_div_cancel' (fun eq => le_antisymm ((weighted_le p f small x).trans eq.le) bot_le)
    (fun eq => absurd eq (ne_of_lt ((mass_bound p x).trans_lt ENNReal.one_lt_top)))).symm
#print axioms compress_ev
end
end Alias29.TableRun
