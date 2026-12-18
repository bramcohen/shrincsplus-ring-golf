import Uniform2754Header
namespace Short2755.Primary.RootGame.Alias29.Draw2754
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
def extra (k : Fin 3) (j : ℕ) := unitCap k * _root_.Alias29.Header.Price.debit k j
theorem eq_cap (k : Fin 3) :
    (npos k:ℚ) * unitCap k = (_root_.Alias29.Header.Price.U2754.factor0 * (250/251) / 10^12) * mult k := by
  fin_cases k <;> decide +kernel
theorem extra_sum (m : Mask (Fin 512)) (k : Fin 3) (n : ℕ) :
    (Distinct.count Census.tier m.allowed k:ℚ) *
        Distinct.single (Reweighted.rate m.weight k) (extra k) n 0 ≤
      _root_.Alias29.Header.Price.U2754.factor0 * (250/251) / 10^12 * (mult k *
        Distinct.single (Reweighted.rate m.weight k) (_root_.Alias29.Header.Price.debit k) n 0) := by
  have p := (Reweighted.control m.limits.1 m.limits.2 k).1
  have z : 0 ≤ Distinct.single (Reweighted.rate m.weight k) (_root_.Alias29.Header.Price.debit k) n 0 := by
    have h := Load.singleMono _ p (f:=fun _ => 0) (nonnegD k) n 0
    simpa [Distinct.empty] using h
  have l : (Distinct.count Census.tier m.allowed k:ℚ) ≤ npos k :=
    Nat.cast_le.mpr (census k _ _ _ _ m.hx m.ha m.hb m.hc m.hd).2
  have e : ∀ n i, Distinct.single (Reweighted.rate m.weight k) (extra k) n i =
      unitCap k * Distinct.single (Reweighted.rate m.weight k) (_root_.Alias29.Header.Price.debit k) n i := by
    intro n i
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [Distinct.single,ih,ih,Distinct.single];ring
  rw [e,←mul_assoc,←mul_assoc,←eq_cap]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (by rw [cap_scale];exact mul_nonneg ratio_pos.le (Load.capPos k))) z

theorem extra_total (w : Row) (hw : w ∈ tightTable) (m : Mask (Fin 512)) :
    ∑ k, (Distinct.count Census.tier m.allowed k:ℚ) *
      Distinct.single (Reweighted.rate m.weight k) (extra k) (2^40+w.cap) 0 ≤ 157263/10^12 := by
  refine (sum_le_sum fun k _ => extra_sum m k _).trans ?_
  rw [←mul_sum]
  have h := _root_.Alias29.Header.Price.U2754.aggregate w hw m.limits.1 m.limits.2 _root_.Alias29.Header.Price.debit
    (fun _ _ h => (if_neg (not_le.mpr h)).le) (fun _ _ h => (if_pos h).le)
  refine le_trans ?_ (show (157892:ℚ)*(250/251)/10^12 ≤ 157263/10^12 by decide +kernel)
  linear_combination (250/251/10^12)*h
#print axioms extra_total
end
end Short2755.Primary.RootGame.Alias29.Draw2754
