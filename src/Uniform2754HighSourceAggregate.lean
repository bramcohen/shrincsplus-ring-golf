import Uniform2754HighSourceTransfer
import Uniform2754HighSourcePay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {n : ℕ}

theorem orderedUnion {Ω : Type} [Fintype Ω] (A : Ω → Prop) (s : Finset (Fin n))
    (j : ℕ) (r : Fin n → ℚ) (mass : ℚ)
    (B : Finset (Fin n) → Equiv.Perm (Fin j) → Ω → Prop)
    (cover : ∀ b, A b → ∃ t ∈ s.powersetCard j, ∃ σ, B t σ b)
    (each : ∀ t ∈ s.powersetCard j, ∀ σ, probability (B t σ) ≤ mass * ∏ a ∈ t, r a) :
    probability A ≤ mass * orderedCost s r j := by
  rw [orderedCost,subsetCost,mul_sum,mul_sum]
  refine bucketUnion A _ (fun t b => ∃ σ, B t σ b) _ cover ?_
  intro t ht
  have q := bucketUnion (fun b => ∃ σ, B t σ b) univ (B t)
    (fun _ => mass * ∏ a ∈ t, r a)
    (fun _ h => by obtain ⟨σ,g⟩ := h;exact ⟨σ,mem_univ _,g⟩)
    (fun σ _ => each t ht σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at q
  exact q.trans (le_of_eq (by ring))

def baseRate (i : ℕ) (U C : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (a : Fin n) : ℚ :=
  if a∈C then 2 else if a∈U then 1 else baseFee (i+1) (r a) * priorFee (d a)

theorem scaleProd (s : Finset (Fin n)) (r : Fin n → ℚ) (q : ℚ) (j : ℕ) :
    orderedCost s (fun a => r a * q) j = orderedCost s r j * q^j := by
  rw [orderedCost,orderedCost,subsetCost,subsetCost,mul_assoc, sum_mul]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro t ht
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp ht).2]

theorem priceAssigned (i : ℕ) (R U C : Finset (Fin n)) (d₁ : Disjoint U R)
    (d₂ : Disjoint C (R ∪ U)) (r : Fin n → ℕ) (d : Fin n → ℤ) (g : ℚ) (one : 1≤g) :
    (((∏ a ∈ R, baseFee (i+1) (r a) * priorFee (d a) : ℕ) : ℚ) / 2048^R.card) *
        (g/2048)^U.card * (2/2048)^C.card ≤
    ∏ a ∈ R ∪ U ∪ C, baseRate i U C r d a * (g/2048) := by
  rw [prod_union d₂.symm,prod_union d₁.symm]
  have pos : 0≤g := by linarith
  have ub (a : Fin n) (ha : a∈U) : baseRate i U C r d a=1 := by
    have e := Finset.disjoint_right.mp d₂ (mem_union_right R ha)
    simp [baseRate,e,ha]
  have rb (a : Fin n) (ha : a∈R) : baseRate i U C r d a =
      ((baseFee (i+1) (r a) * priorFee (d a):ℕ):ℚ) := by
    have e := Finset.disjoint_right.mp d₂ (mem_union_left U ha)
    simp [baseRate,e,Finset.disjoint_right.mp d₁ ha]
  have cb (a : Fin n) (ha : a∈C) : baseRate i U C r d a=2 := by simp [baseRate,ha]
  simp only [prod_mul_distrib,prod_const,prod_congr rfl rb,prod_congr rfl ub,
    prod_congr rfl cb,one_pow,one_mul,Nat.cast_prod,Nat.cast_mul]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul _ le_rfl (by positivity) (by positivity)
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)) (by positivity)
  · rw [←mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
#print axioms orderedUnion
#print axioms priceAssigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
