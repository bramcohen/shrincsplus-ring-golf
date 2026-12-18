import Uniform2754OrdinaryHistoryPremiumFactor
import Uniform2754OrdinaryHistoryDutyCap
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

theorem cheapLabel (un : unique g) (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (a : Labeling m H) (f : Fin 4 → Bool)
    (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B)
    (cut : ∀ r t,count g r < k+m.card*2 → V r t = 0) :
    (∑ i : Choices g u b f (role a), ∑ t,
      (∏ j,cost (g j) u b (mark (picked i) j) (picked i j)) * V (picked i) t) ≤
      (radix b:ℚ)^Fintype.card H * B/z^k *
        (((1+z/128)^Fintype.card H * 64) * (1/64:ℚ)^(m.card*2)) := by
  have zp : 0 < z := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (factorCheap un hu old zp.le a f) (by positivity))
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

def cheapAllowance (q k : ℕ) (m : Mask) (z B : ℚ) :=
  (q.descFactorial (m.card*2):ℚ) * (B/z^k *
    (((1+z/128)^q * 64) * (1/64:ℚ)^(m.card*2)))

theorem cheapJoint (un : unique g) (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B)
    (cut : ∀ r t,count g r < k+m.card*2 → V r t = 0) :
    jointSum g u b f m mark V / (radix b:ℚ)^Fintype.card H ≤
      cheapAllowance (Fintype.card H) k m z B := by
  have h := (Paths.limits b).1
  rw [div_le_iff₀ (by positivity)]
  unfold jointSum
  apply le_trans (sum_le_sum (s:=univ) (fun a _ => cheapLabel un hu old hz hB a f mark cap cut))
  unfold Labeling cheapAllowance
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem cheapCut (un : unique g) (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B) :
    jointSum g u b f m mark V / (radix b:ℚ)^Fintype.card H ≤
      jointSum g u b f m mark (kept (b:=b) k m g V) / (radix b:ℚ)^Fintype.card H +
        cheapAllowance (Fintype.card H) k m z B := by
  let K := kept (b:=b) k m g V
  let T := fun r t => V r t - K r t
  have a (r t) : T r t ≤ B := by
    unfold T K kept
    split
    · simpa only [sub_self] using (show V r t - V r t ≤ B by linarith)
    simpa using cap r t
  have h (r t) (e : count g r < k+m.card*2) : T r t = 0 := by simp [T,K,kept,e]
  have eq : jointSum g u b f m mark T = jointSum g u b f m mark V - jointSum g u b f m mark K := by
    simp only [jointSum,T,mul_sub,sum_sub_distrib]
  have l := cheapJoint un hu old hz hB f mark a h
  rw [eq,sub_div] at l
  rw [add_comm]
  exact sub_le_iff_le_add.mp l

theorem cheap28 {q : ℕ} (hq : q ≤ 28) (hz : 1 ≤ z) (hB : 0 ≤ B) :
    cheapAllowance q k m z B ≤ B*(((1+z/128)^28 * 64)/z^k)*(49/256:ℚ)^m.card := by
  have zp : 0 < z := by linarith
  have p : (q.descFactorial (m.card*2):ℚ) ≤ 28^(m.card*2) := by
    exact_mod_cast (Nat.descFactorial_le_pow q _).trans (Nat.pow_le_pow_left hq _)
  have e : (1+z/128)^q ≤ (1+z/128)^28 := pow_le_pow_right₀ (by linarith) hq
  unfold cheapAllowance
  apply le_trans (mul_le_mul p (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by norm_num : (0:ℚ) ≤ 64)) (by positivity)) (by positivity)) (by positivity) (by positivity))
  apply le_of_eq
  rw [show (49/256:ℚ)^m.card = 28^(m.card*2)*(1/64:ℚ)^(m.card*2) by
    rw [←mul_pow,Nat.mul_comm,pow_mul];norm_num]
  ring

theorem cheapDefer {f : Fin 4 → Bool} (un : unique g) (hu : Width u) (h : domain b g) (k : ℕ)
    (hz : 1 ≤ z) (hB : 0 ≤ B)
    {V : (H → Choice) → (H → Fin (radix b)) → ℚ}
    (cap : ∀ r t,V r t ≤ B) :
    jointSum g u b f m defer V / (radix b:ℚ)^Fintype.card H ≤
      jointSum g u b f m defer (kept (b:=b) k m g V) / (radix b:ℚ)^Fintype.card H +
        cheapAllowance (Fintype.card H) k m z (B/rebate m) := by
  have o := rebatePositive m
  rw [adjusted,adjusted (V:=kept (b:=b) k m g V)]
  let W := fun r t => V r t / couponFactor r 2 / rebate m
  have e : (fun r t => kept (b:=b) k m g V r t / couponFactor r 2 / rebate m)
      = kept (b:=b) k m g W := by
    funext r t
    unfold kept W
    split <;> simp
  rw [e]
  apply cheapCut un hu (fun j => empty u b (h j)) hz (by positivity) f _
  intro r t
  have p : 1 ≤ couponFactor r 2 := by unfold couponFactor;split <;> norm_num
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right
    (cap r t) (by linarith : 0 ≤ couponFactor r 2)).trans (div_le_self hB p)) o.le

#print axioms cheapDefer
#print axioms cheap28

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
