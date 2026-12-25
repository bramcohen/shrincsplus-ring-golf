import Uniform2754Header
import Uniform2754DrawPPrice
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open _root_.Alias29.Header.Price Distinct
def extra (P : _root_.Alias29.U2754.DigestP.Point) (k : Fin 3) (j : ℕ) :=
  unitCap P k * _root_.Alias29.Header.Price.debit k j
theorem extra_sum (P : _root_.Alias29.U2754.DigestP.Point) (f : ℚ)
    (eq_cap : ∀ k : Fin 3, (npos k:ℚ) * unitCap P k = (f * (250/251) / 10^12) * mult k)
    (m : Mask (Fin 512)) (k : Fin 3) (n : ℕ) :
    (Distinct.count Census.tier m.allowed k:ℚ) *
        Distinct.single (Reweighted.rate m.weight k) (extra P k) n 0 ≤
      f * (250/251) / 10^12 * (mult k *
        Distinct.single (Reweighted.rate m.weight k) (_root_.Alias29.Header.Price.debit k) n 0) := by
  have p := (Reweighted.control m.limits.1 m.limits.2 k).1
  have z : 0 ≤ Distinct.single (Reweighted.rate m.weight k) (_root_.Alias29.Header.Price.debit k) n 0 := by
    have h := Load.singleMono _ p (f:=fun _ => 0) (nonnegD k) n 0
    simpa [Distinct.empty] using h
  have l : (Distinct.count Census.tier m.allowed k:ℚ) ≤ npos k :=
    Nat.cast_le.mpr (census k _ _ _ _ m.hx m.ha m.hb m.hc m.hd).2
  have e : ∀ n i, Distinct.single (Reweighted.rate m.weight k) (extra P k) n i =
      unitCap P k * Distinct.single (Reweighted.rate m.weight k) (_root_.Alias29.Header.Price.debit k) n i := by
    intro n i
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [Distinct.single,ih,ih,Distinct.single];ring
  rw [e,←mul_assoc,←mul_assoc,←eq_cap k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (by rw [cap_scale P];exact mul_nonneg (ratio_pos P).le (Load.capPos k))) z
#print axioms extra_sum
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
