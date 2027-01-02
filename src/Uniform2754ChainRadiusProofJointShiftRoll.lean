import Uniform2754ChainRadiusProofJointShiftRollValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000



theorem denominators {u : ℕ} (hu : Width u) (b : ℕ) (hb : b ≤ 7) :
    0 < den u b ∧ 0 < radix b := by
  rcases hu with h|h|h <;> subst u <;> interval_cases b <;> decide

theorem rollEq {u : ℕ} (hu : Width u) (q R : ℕ) (F : Kernel) (t : ℕ) :
    TaggedTransfer.roll u q (toScalar R F) t = toScalar (rollUnit u q R t) (rollFee u q F t) := by
  induction t with
  | zero =>
    funext i j w
    simp only [TaggedTransfer.roll,toScalar,rollUnit,rollFee]
    exact max_eq_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  | succ t ih =>
    obtain ⟨hd,hb⟩ := denominators hu (7-(t+1)) (by omega)
    funext i j w
    simp only [TaggedTransfer.roll,ih]
    rw [advanceEq _ _ _ _ _ _ _ _ hd hb]
    exact max_eq_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem earlyEq {u : ℕ} (hu : Width u) (q b R : ℕ) (hb : b ≤ 7) (F : Kernel) (w : Window) :
    TaggedTransfer.early u q b (toScalar R F) w =
      (earlyFee u q b F w:ℚ)/advanceUnit u b q (rollUnit u q R (7-(b+1))) := by
  obtain ⟨hd,hr⟩ := denominators hu b hb
  unfold TaggedTransfer.early earlyFee
  rw [rollEq hu]
  have eq (D : ℕ) (V : Kernel) :
      (fun i j y => if j then toScalar D V i true y else 0) =
      toScalar D (fun i j y => if j then V i true y else 0) := by
    funext i j y
    cases j <;> simp [toScalar]
  rw [eq,advanceEq _ _ _ _ _ _ _ _ hd hr]
#print axioms earlyEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
