import Uniform2754RimArithmeticEndEvents

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Pool
set_option maxHeartbeats 2000000

private def Response (f : Pattern → ℕ) : Prop :=
  eval lagHist (fun p => (f p : ℤ)) = 2 * eval costPatterns (fun p => (f p : ℤ))

private theorem resp_zero : Response (fun _ => 0) := by
  have z (L : Hist Pattern) : eval L (fun _ => 0) = 0 := by
    induction L with
    | nil => rfl
    | cons z L ih => rw [eval_cons,ih,mul_zero,zero_add]
  simp only [Response,Nat.cast_zero,z,mul_zero]

private theorem resp_mul (n : ℕ) {f : Pattern → ℕ} (hf : Response f) :
    Response (fun p => n * f p) := by
  unfold Response at *
  simp only [Nat.cast_mul,eval_left,hf]
  ring

private theorem resp_sum {α : Type} (L : List α) (g : α → Pattern → ℕ)
    (h : ∀ t, Response (g t)) :
    Response (fun p => (L.map fun t => g t p).sum) := by
  induction L with
  | nil => exact resp_zero
  | cons z L ih =>
    have hz := h z
    unfold Response at *
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,eval_add,hz,ih,mul_add]

private theorem respX (g : List Bool → ℕ) (t : Word) :
    Response (fun p => g (bits p) * x 0 p t) := by
  have h (p : Pattern) := (eval_primary (fun b => (g b:ℤ)) t (bits p) 0 p).1
  have e := events_eval (fun z => (g z.1:ℤ) * eventX t z)
  simp only [h] at e
  simp only [Response,Nat.cast_mul]
  exact e

private theorem respY (g : List Bool → ℕ) (t : Word) :
    Response (fun p => g (bits p) * y 0 p t) := by
  have h (p : Pattern) := (eval_primary (fun b => (g b:ℤ)) t (bits p) 0 p).2
  have e := events_eval (fun z => (g z.1:ℤ) * eventY t z)
  simp only [h] at e
  simp only [Response,Nat.cast_mul]
  exact e

private theorem respFactor (g : List Bool → ℕ) (t : Word) (j : ℕ) :
    Response (fun p => g (bits p) *
      (Nat.choose 1 j * x 0 p t ^ (1-j) * y 0 p t ^ j)) := by
  match j with
  | 0 => simpa only [Nat.choose_zero_right,Nat.sub_zero,pow_one,pow_zero,one_mul,mul_one]
      using respX g t
  | 1 => simpa only [Nat.choose_self,Nat.sub_self,pow_one,pow_zero,one_mul] using respY g t
  | n+2 =>
    simp only [Nat.choose_eq_zero_of_lt (show 1 < n+2 by omega),zero_mul,mul_zero]
    exact resp_zero

private theorem coeffResponse (t : Word) (c i : ℕ) :
    Response (fun p => coeff p t c 1 i) := by
  unfold coeff
  apply resp_sum (List.range (i+1)) (fun k p =>
    (c.choose k * a p t ^ (c-k) * b p t ^ k) *
    (Nat.choose 1 (i-k) * x 0 p t ^ (1-(i-k)) * y 0 p t ^ (i-k)))
  intro k
  have e := respFactor (fun s =>
    c.choose k * a (blank s) t ^ (c-k) * b (blank s) t ^ k) t (i-k)
  simp only [a,b,exits,lose,depart_bits,clear_bits] at e ⊢
  exact e

theorem lagSum (c i : ℕ) :
    selections 4 (fun s => (kernel (lag s) c 1 i : ℤ)) =
      2 * eval costPatterns (fun p => (kernel p c 1 i : ℤ)) := by
  have h : Response (fun p => kernel p c 1 i) := by
    unfold kernel
    apply resp_mul
    apply resp_sum words (fun z p => z.2 * coeff p z.1 c 1 i)
    intro z
    exact resp_mul _ (coeffResponse z.1 c i)
  unfold Response lagHist at h
  simp only [eval_bind,eval_emit,eval_signedBits] at h
  exact h

#print axioms lagSum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
