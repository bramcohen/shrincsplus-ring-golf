import Alias29ColumnFinal
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open Windows RateAudit Finset Counter92 ShrincsGolfCandidate.CodeW
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Alt131.Bucket
open _root_.Alias29.Shortage (Ans)
local instance : NeZero Column.cols := ⟨by decide +kernel⟩

variable {I K : Type} (keys : ProbComp K) (lower : K → ProbComp I)
  (plan : I → Column.Top.Plan Sites) (reward : I → (Sites → Ans) → Ans → ℚ)
  (nn : ∀ i z y, 0 ≤ reward i z y)
abbrev Cell := Column.Table Sites × Fin (Q+1) × Fin 5
def sampleCell : ProbComp Cell := do
  let z ← Counter92.uniform (Column.Table Sites)
  let u ← Counter92.uniform (Fin (Q+1))
  let s ← Counter92.uniform (Fin 5)
  pure (z,u,s)

def payoff (i : I) (c : Cell) :=
  Column.projected (Column.Top.policy (plan i)) (reward i) c.1 c.2.1.val c.2.2

def average (i : I) := umean (Column.Table Sites) fun z =>
  rectangle (Column.projected (Column.Top.policy (plan i)) (reward i) z)

theorem rect_mean (v : ℕ → Fin 5 → ℚ) :
    rectangle v = umean (Fin (Q+1)) (fun u => umean (Fin 5) (v u.val)) := by
  unfold rectangle umean
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [Fintype.card_fin,←Finset.sum_div,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem sameMean {A : Type} (a b : Fintype A) (f : A → ℚ) :
    @umean A a f = @umean A b f :=
  congrArg (fun inst => @umean A inst f) (Subsingleton.elim _ _)

include nn
theorem average_nn (i : I) : 0 ≤ average plan reward i := by
  apply umean_nonneg
  intro z
  rw [rect_mean]
  exact umean_nonneg fun u => umean_nonneg fun s => Column.projNN _ _ (nn i) z _ _

theorem expectation (i : I) :
    expectedValue sampleCell (fun c => ENNReal.ofReal (payoff plan reward i c:ℝ)) =
      ENNReal.ofReal (average plan reward i:ℝ) := by
  simp only [sampleCell,expectedValue_bind,expectedValue_pure,average,rect_mean]
  rw [←uniformMean _ (fun z => umean_nonneg fun u =>
      umean_nonneg fun s => Column.projNN _ _ (nn i) z _ _)]
  apply congrArg (expectedValue _)
  funext z
  rw [←uniformMean _ (fun u => umean_nonneg fun s => Column.projNN _ _ (nn i) z _ _)]
  apply congrArg (expectedValue _)
  funext u
  exact uniformMean _ (fun s => Column.projNN _ _ (nn i) z _ _)


def actual (k : K) :=
  expectedValue (lower k) fun i =>
    expectedValue sampleCell (fun c => ENNReal.ofReal (payoff plan reward i c:ℝ))

theorem bridge (r : Sample (keys >>= lower)) :
    (Column.rectangleAvg r.law (fun i => Column.Top.policy (plan (r.out i)))
      (fun i => reward (r.out i)) : ℝ) =
    (expectedValue keys (actual lower plan reward)).toReal := by
  have eq := r.lift (average plan reward) (average_nn plan reward nn)
  rw [expectedValue_bind] at eq
  have h : 0 ≤ r.law.ev (fun i => average plan reward (r.out i)) :=
    sum_nonneg fun i _ => mul_nonneg (r.law.pos i) (average_nn plan reward nn _)
  unfold actual
  simp only [expectation plan reward nn]
  rw [←eq,ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr h)]
  unfold Column.rectangleAvg average
  apply congrArg (Rat.cast (K:=ℝ))
  apply congrArg (r.law.ev)
  funext i
  exact sameMean _ _ _
#print axioms bridge
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
