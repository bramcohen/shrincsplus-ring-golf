import RootRouteAvgRest
import RootGuardCertMoments
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light.Residual
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000

variable (i : Fin 31) (B : Fin (load i) → Path) (j k : Fin 512)
def discount := if occupancy i B j = 1 then (7092:ℚ)/(1020*2548) else 1

theorem gateCompare : GG i B j k ≤ discount i B j * G i B k := by
  have rn {n : ℕ} (z : Fin n → Guard) : 0 ≤ ratio z :=
    umean_nonneg fun g => by split <;> norm_num
  have ru {n : ℕ} (z : Fin n → Guard) : ratio z ≤ 1 := umean_le_one_of_ind _
  have gn : 0 ≤ G i B k := umean_nonneg fun z => rn z
  unfold GG
  split
  next e =>
    subst k
    unfold discount G
    split
    next h =>
      rw [h,Cert.lawOne.1,← show (fun x : ℚ => x^2) = (fun x => x*x) by simp [pow_two],
        Cert.lawOne.2]
      norm_num
    next =>
      rw [one_mul]
      exact umean_mono fun z => mul_le_of_le_one_right (rn z) (ru z)
  next =>
    apply mul_le_mul_of_nonneg_right _ gn
    unfold discount G
    split
    next h => rw [h,Cert.lawOne.1]; norm_num
    next => 
      rw [← umean_const (Fin (occupancy i B j) → Guard) 1]
      exact umean_mono fun z => ru z

variable (p t : Path)
def cap := unitMass i * factorBound i B p * discount i B (owner i p)
theorem pair :
    umean (Draw i) (fun x => chunk i B x.1 x.2 p * chunk i B x.1 x.2 t) ≤
    cap i B p * umean (Draw i) (fun x => chunk i B x.1 x.2 t) := by
  rw [umean_prod,umean_prod,←umean_mul_left]
  apply umean_mono
  intro r
  change umean (Guards i) (fun a =>
    beforeGuard i B r p * gateFraction i (affix B r) a (owner i p) *
      (beforeGuard i B r t * gateFraction i (affix B r) a (owner i t))) ≤
    cap i B p * umean (Guards i) (fun a =>
      beforeGuard i B r t * gateFraction i (affix B r) a (owner i t))
  simp only [mul_mul_mul_comm (beforeGuard i B _ p) _ (beforeGuard i B _ t),
    umean_mul_left,gatePair,gateMean]
  have hp := upper i B r p
  have ht := (upper i B r t).1
  have nn : 0 ≤ GG i B (owner i p) (owner i t) := by
    rw [←gatePair i _ _ B r]
    apply umean_nonneg
    intro a
    apply mul_nonneg <;> apply umean_nonneg <;> intro g <;> unfold gateScore <;> split <;> norm_num
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hp.2 ht) (gateCompare i B _ _) nn
    (mul_nonneg (hp.1.trans hp.2) ht)).trans
  unfold cap
  exact le_of_eq (by ring)
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light.Residual
