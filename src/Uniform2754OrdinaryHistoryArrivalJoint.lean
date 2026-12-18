import Uniform2754OrdinaryHistoryArrivalProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b k : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z B : ℚ} {m : Mask}
    {V : (H → Choice) → (H → Fin (radix b)) → ℚ}

theorem pricedLabel (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (a : Labeling m H) (f : Fin 4 → Bool)
    (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B)
    (cut : ∀ r t,count g r < k+m.card*2 → V r t = 0) :
    (∑ i : Choices g u b f (role a), ∑ t,
      (∏ j,cost (g j) u b (mark (picked i) j) (picked i j)) * V (picked i) t) ≤
      (radix b:ℚ)^Fintype.card H * B/z^k *
        ((1+z/32)^Fintype.card H * (1/64:ℚ)^(m.card*2)) := by
  have zp : 0 < z := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (factorBound hu old zp.le a f) (by positivity))
  unfold factor
  rw [Fintype.prod_sum,mul_sum]
  apply sum_le_sum
  intro i _
  let r := picked i
  let W := ∏ j,single u b z (role a j) (g j) (r j)
  have nonneg : 0 ≤ W := by
    apply prod_nonneg
    intro j _
    unfold single
    apply mul_nonneg (costPos ..)
    split <;> positivity
  apply le_trans (b:=∑ _ : H → Fin (radix b), B/z^k*W) (sum_le_sum ?_)
  · rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow]
    change _ ≤ _ * W
    exact le_of_eq (by ring)
  intro t _
  by_cases e : count g r < k+m.card*2
  · rw [cut r t e,mul_zero]
    positivity
  let C := ∏ j,cost (g j) u b (mark r j) (r j)
  have nn : 0 ≤ C := prod_nonneg (fun _ _ => costPos ..)
  apply (mul_le_mul_of_nonneg_left (cap r t) nn).trans
  have h : C*z^k ≤ W := inflation hz a r (mark r) (not_lt.mp e)
  calc
    C*B = B/z^k*(C*z^k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

def allowance (q k : ℕ) (m : Mask) (z B : ℚ) :=
  (q.descFactorial (m.card*2):ℚ) * (B/z^k *
    ((1+z/32)^q * (1/64:ℚ)^(m.card*2)))

theorem pricedJoint (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B)
    (cut : ∀ r t,count g r < k+m.card*2 → V r t = 0) :
    jointSum g u b f m mark V / (radix b:ℚ)^Fintype.card H ≤
      allowance (Fintype.card H) k m z B := by
  have h := (Paths.limits b).1
  rw [div_le_iff₀ (by positivity)]
  unfold jointSum
  apply le_trans (sum_le_sum (s:=univ) (fun a _ => pricedLabel hu old hz hB a f mark cap cut))
  unfold Labeling allowance
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms pricedJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
