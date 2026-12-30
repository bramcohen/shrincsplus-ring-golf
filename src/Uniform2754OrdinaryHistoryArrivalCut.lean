import Uniform2754OrdinaryHistoryArrivalJoint
import Alias29ContactsBackward
import Alias29GuardObservation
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

def kept (k : ℕ) (m : Mask) (g : H → Status)
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ) (r : H → Choice) (t : H → Fin (radix b)) :=
  if count g r < k+m.card*2 then V r t else 0

theorem truncation (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B) :
    jointSum g u b f m mark V / (radix b:ℚ)^Fintype.card H ≤
      jointSum g u b f m mark (kept (b:=b) k m g V) / (radix b:ℚ)^Fintype.card H +
        allowance (Fintype.card H) k m z B := by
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
  have l := pricedJoint hu old hz hB f mark a h
  rw [eq,sub_div] at l
  rw [add_comm]
  exact sub_le_iff_le_add.mp l

theorem bound28 {q : ℕ} (hq : q ≤ 28) (hz : 1 ≤ z) (hB : 0 ≤ B) :
    allowance q k m z B ≤ B*((1+z/32)^28/z^k)*(49/256:ℚ)^m.card := by
  have zp : 0 < z := by linarith
  have p : (q.descFactorial (m.card*2):ℚ) ≤ 28^(m.card*2) := by
    exact_mod_cast (Nat.descFactorial_le_pow q _).trans (Nat.pow_le_pow_left hq _)
  have e : (1+z/32)^q ≤ (1+z/32)^28 := pow_le_pow_right₀ (by linarith) hq
  unfold allowance
  apply le_trans (mul_le_mul p (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity)) (by positivity) (by positivity))
  apply le_of_eq
  rw [show (49/256:ℚ)^m.card = 28^(m.card*2)*(1/64:ℚ)^(m.card*2) by
    rw [←mul_pow,Nat.mul_comm,pow_mul];norm_num]
  ring

theorem cut16 (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B) :
    jointSum g u b f m mark V / (radix b:ℚ)^Fintype.card H ≤
      jointSum g u b f m mark (kept (b:=b) 16 m g V) / (radix b:ℚ)^Fintype.card H +
        B*(2/(10:ℚ)^16)*(49/256:ℚ)^m.card := by
  refine (truncation hu old (z:=43) (by norm_num) hB f mark cap).trans (add_le_add le_rfl ?_)
  apply (bound28 hq (by norm_num) hB).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hB) (by positivity)

#print axioms truncation
#print axioms bound28
#print axioms cut16
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
