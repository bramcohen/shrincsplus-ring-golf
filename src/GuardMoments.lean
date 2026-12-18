import RootGate
import Expand
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n k : ℕ}
def miss (g : Fin k → Guard) (p : Fin k × Fin 3) (h : Guard) : ℚ :=
  if test (g p.1) h p.2 then 0 else 1

def compressed (n : ℕ) (g : Fin k → Guard) :=
  ∑ s ∈ (univ : Finset (Fin k × Fin 3)).powerset, (-1:ℚ)^s.card *
    (∑ h : Guard, ∏ p ∈ s, miss g p h)^n

theorem point (z : Fin n → Guard) (g : Fin k → Guard) :
    (∏ l, if passesGuard z (g l) then (1:ℚ) else 0) =
    ∏ p : Fin k × Fin 3, (1 - ∏ i, miss g p (z i)) := by
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro l _
  by_cases h : passesGuard z (g l)
  · rw [if_pos h]
    symm
    apply prod_eq_one
    intro d _
    obtain ⟨i,hi⟩ := h d d.isLt
    rw [prod_eq_zero (mem_univ i) (show miss g (l,d) (z i) = 0 from if_pos hi),sub_zero]
  · rw [if_neg h]
    unfold passesGuard at h
    push Not at h
    obtain ⟨d,hd,f⟩ := h
    symm
    apply prod_eq_zero (mem_univ (⟨d,hd⟩ : Fin 3))
    rw [prod_eq_one (fun i _ => show miss g (l,⟨d,hd⟩) (z i) = 1 from if_neg (f i)),sub_self]

theorem countTests (n : ℕ) (g : Fin k → Guard) :
    (∑ z : Fin n → Guard, ∏ l, if passesGuard z (g l) then (1:ℚ) else 0) =
    compressed n g := by
  simp_rw [point]
  simpa [compressed] using ExactJoint.compress
    (fun p (_ : Fin n) h => miss g p h) (fun _ _ => 1)

theorem momentLaw (n k : ℕ) :
    law n (fun x => x^k) =
      (∑ g : Fin k → Guard, compressed n g) / (1020:ℚ)^k / (1020:ℚ)^n := by
  unfold law ratio umean
  rw [Fintype.card_fun,Fintype.card_fin,size,Nat.cast_pow,Nat.cast_ofNat]
  simp only [div_pow,← sum_div]
  have e (z : Fin n → Guard) :
      (∑ g, if passesGuard z g then (1:ℚ) else 0)^k =
      ∑ g : Fin k → Guard, ∏ l, if passesGuard z (g l) then (1:ℚ) else 0 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) g => if passesGuard z g then (1:ℚ) else 0)]
    simp
  simp_rw [e]
  rw [sum_comm]
  simp_rw [countTests]
#print axioms momentLaw
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
