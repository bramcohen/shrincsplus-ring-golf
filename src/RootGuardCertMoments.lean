import RootGuardCertOne
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem roots (h : Guard) :
    ratio (fun _ : Fin 1 => h) = (hits (digitsOf 14 h.2.val) : ℚ) / 1020 := by
  unfold ratio umean
  rw [size,Nat.cast_ofNat,Fintype.sum_prod_type,sum_comm]
  unfold hits
  rw [← ranks]
  simp only [Nat.cast_sum]
  apply congrArg (fun z : ℚ => z/1020)
  apply sum_congr rfl
  intro x _
  rw [← localSum _ _ h.1]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_congr rfl
  intro l _
  exact if_congr (pass (l,x) h) rfl rfl

theorem single (k : ℕ) :
    law 1 (fun r => r^k) = 4 * (total k : ℚ) / 1020^k / 1020 := by
  unfold law
  rw [← umean_equiv (Equiv.funUnique (Fin 1) Guard).symm]
  change umean Guard (fun h => (ratio (fun _ : Fin 1 => h))^k) = _
  simp_rw [roots,div_pow]
  unfold umean total
  rw [size,Nat.cast_ofNat,Fintype.sum_prod_type,←ranks]
  simp only [← sum_div,Nat.cast_sum,Nat.cast_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem lawOne : law 1 id = 2548 / 1020^2 ∧ law 1 (fun x => x^2) = 7092 / 1020^3 := by
  have h := single 1
  simp only [pow_one,pair.1] at h
  constructor
  · change law 1 (fun x => x) = _
    rw [h]
    norm_num
  · rw [single,pair.2]
    norm_num
#print axioms lawOne
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
