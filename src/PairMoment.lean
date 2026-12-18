import FullGuard
import RootGuardCertEval

namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

abbrev Atom := Guard × Mask
def sign (m : Mask) : ℚ :=
  (if m.1 then -1 else 1) * (if m.2.1 then -1 else 1) * (if m.2.2 then -1 else 1)
def weight (a : Atom) := sign a.2
def active (a : Atom) (h : Guard) := event a.2 a.1 h
def countBoth (a b : Atom) : ℕ := ∑ h : Guard, active a h * active b h

theorem one {n : ℕ} (g : Guard) (z : Fin n → Guard) :
    (if passesGuard z g then (1:ℚ) else 0) = ∑ m : Mask, sign m * dropMask m g z := by
  have e : dropMask (false,false,false) g z = 1 := by
    simp [dropMask,event,choose3]
  rw [expand]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sign,if_true,Bool.false_eq_true,if_false,e]
  ring

theorem single {n : ℕ} (z : Fin n → Guard) :
    (∑ g : Guard, if passesGuard z g then (1:ℚ) else 0) =
    ∑ a : Atom, weight a * ∏ i, (active a (z i) : ℚ) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun g _ => one g z

theorem joint (n : ℕ) (a b : Atom) :
    (∑ z : Fin n → Guard, (weight a * ∏ i, (active a (z i) : ℚ)) *
      (weight b * ∏ i, (active b (z i) : ℚ))) =
      weight a * weight b * (countBoth a b : ℚ)^n := by
  simp only [mul_mul_mul_comm (weight a) _ (weight b),←prod_mul_distrib,←mul_sum]
  rw [←Fintype.prod_sum (fun (_ : Fin n) h => (active a h : ℚ) * active b h)]
  simp only [prod_const,card_univ,Fintype.card_fin,countBoth,Nat.cast_sum,Nat.cast_mul]

def eval (n : ℕ) := ∑ a : Atom, ∑ b : Atom, weight a * weight b * (countBoth a b : ℚ)^n

theorem secondLaw (n : ℕ) :
    FullGuard.second n = eval n / 1020^2 / 1020^n := by
  unfold FullGuard.second law ratio umean
  rw [Fintype.card_fun,Fintype.card_fin,size,Nat.cast_pow,Nat.cast_ofNat]
  simp only [div_pow,←sum_div,single]
  congr 2
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← joint n a b]
  exact sum_congr rfl fun _ _ => mul_comm _ _
#print axioms secondLaw
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
