import Uniform2754FinalPay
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
open Final2754
variable {f : Failures} (h : usable f) (t : Carry)
theorem atMostOne (n : ℕ) (s : Cache) (k : ℕ) : prob h t n s k ≤ 1 := by
  unfold prob
  induction n generalizing s k with
  | zero => rw [scan]; norm_num
  | succ n ih =>
    cases k with
    | zero => rw [scan]; norm_num
    | succ k =>
      rw [scan]
      apply Event.capMean
      intro x
      split
      · norm_num
      · rw [zero_add]; exact ih _ _

include t in
theorem cost_nn (a : SetData) (q : ℕ) (w : Row) : 0 ≤ cost a q w := by
  have c : 0 ≤ Alt131.c := by decide +kernel
  have r : 0 ≤ Draw2754.acceptance := by decide +kernel
  have m (n : ℕ) := avg_nn a t n
  unfold cost earlyCharge
  refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg c (mul_nonneg r (m _)))) ?_
  split
  · exact add_nonneg (mul_nonneg (by norm_num) (m _)) (by positivity)
  · exact add_nonneg (by positivity) (mul_nonneg (by positivity) (m _))

variable {Msg : Type} [DecidableEq Msg] [Fintype Msg] (u : Input) (adv : Adv Salt Msg Answer) (q n : ℕ)

def charge := Pr[detBad event | detGame (config (game (data h) u)) adv q (2^40)] +
      ENNReal.ofReal ((1-(tries h u.t)^n : ℚ):ℝ)

theorem charge_bound (hi : q ≤ 2^127) :
    ∃ w, (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) ∧ 2^40+w.cap ≤ Weak.Nmax ∧
      charge h u adv q n ≤ ENNReal.ofReal (weakBill h q w u.t n : ℝ) := by
  obtain ⟨w,row,cap,paid⟩ := choose (data h) u adv q hi
  refine ⟨w,row,cap,(add_le_add paid le_rfl).trans ?_⟩
  have m : 0 ≤ 1-(tries h u.t)^n := sub_nonneg.mpr
    (pow_le_one₀ (nonnegative _ _ _ _ _) (atMostOne _ _ _ _ _))
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (cost_nn u.t _ _ _))
    (Rat.cast_nonneg.mpr m),←Rat.cast_add]
  exact le_rfl
#print axioms charge_bound
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
