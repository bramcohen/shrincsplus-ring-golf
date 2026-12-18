import TrioGrouping
import RootRouteAvgRest
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def fee (n : ℕ) (z : ℚ) := best (z * Cert.exactMean n) (z^2 * RootSize.second n)

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p : Phys)
def diagCost := ∑ v, fee (number i B R v) (direct i B R v)
theorem meanNN (n : ℕ) : 0 ≤ Cert.exactMean n := by unfold Cert.exactMean; positivity
theorem squareNN (n : ℕ) : 0 ≤ RootSize.second n := by
  unfold RootSize.second Cert.secondBound
  split_ifs <;> first | exact meanNN _ | norm_num
theorem posTilt {m s : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) : 0 ≤ tilt m s := by
  have hd := (repricing .equal).1
  unfold tilt
  split <;> positivity
theorem trimNN : 0 ≤ trimmed i B R p :=
  mul_nonneg (posTilt (mul_nonneg (directNN i B R p) (meanNN _))
    (mul_nonneg (sq_nonneg _) (squareNN _))) (directNN i B R p)
theorem trimLE : trimmed i B R p ≤ direct i B R p :=
  mul_le_of_le_one_left (directNN i B R p) (admissible _ _ (mul_nonneg (directNN i B R p) (meanNN _)))

theorem moments :
    umean (Light.Guards i) (fun a => part i B R p a (direct i B R)) =
      direct i B R p * Cert.exactMean (number i B R p) ∧
    umean (Light.Guards i) (fun a => (part i B R p a (direct i B R))^2) ≤
      (direct i B R p)^2 * RootSize.second (number i B R p) := by
  simp only [part,umean_mul_left,mul_pow,number]
  constructor
  · exact congrArg (fun x => direct i B R p * x)
      ((Light.gateLaw i _ (dest i p) id).trans (Cert.actual _ (Cert.countBound i _ _)))
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Light.gateLaw i _ _ (fun x => x^2)]
    exact RootSize.bound _ (Cert.countBound i _ _)
theorem diagBound :
    umean (Light.Guards i) (fun a => RootSize.diagonal (fun v => part i B R v a (direct i B R))
      (fun v => part i B R v a (trimmed i B R))) ≤ diagCost i B R := by
  unfold RootSize.diagonal diagCost
  rw [umean_sum]
  apply sum_le_sum
  intro v _
  have h := moments i B R v
  have e (a : Light.Guards i) : part i B R v a (trimmed i B R) =
      multiplier i B R v * part i B R v a (direct i B R) := by
    unfold part trimmed
    rw [mul_assoc]
  simp_rw [e]
  exact RootSize.singlePath _ _ _ h.1 h.2
#print axioms diagBound
#print axioms trimNN
#print axioms trimLE
end
end Short2755.Primary.Trio
