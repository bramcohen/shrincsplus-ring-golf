import Uniform2754CarrierTransport

/-! Read the constant term of a verified reuse roll as a rational bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Moments
open Polynomial Finset _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 1800000

theorem at_zero (P : Polynomial ℕ) : substY 0 P = (P.coeff 0 : ℚ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,hP,hQ,coeff_add,Nat.cast_add]
  | monomial n a =>
    cases n <;> simp [substY,eval₂_monomial,coeff_monomial]

theorem scalar (S : Finset Census) (T : Table) (w : Block) (f : ℕ → ℚ)
    (H : ℕ) (bound : ∀ p ∈ S, demand p ≤ H)
    (m : Census → ℕ) (weights : ℕ → Polynomial ℕ) (A B : ℚ)
    (scale : ∀ p ∈ S, (m p : ℚ)*3^(p.a+p.b+p.c+p.d) = A*T p)
    (hw : ∀ t ∈ range (H+1), (weights t).coeff 0 = B * (f t * (t.factorial : ℚ)))
    (Q : Polynomial ℕ) {b L n : ℕ} (hn : 0 < n)
    (ok : validate b L H n (atXY (fiber S m)) (atXY (reversed H weights))
      (fun x => Q.eval x) = true) :
    A * B * (∑ p ∈ S, T p * ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
        reuse p.b p.c p.d j l * f (j+l)) ≤ (Q.coeff 0 : ℚ) := by
  have h := transport S T w 0 f H bound (fiber S m) weights A B
    (fiber_eq S m T A 0 scale) (by
      intro t ht
      simpa only [at_zero,add_zero,one_pow,mul_one] using hw t ht)
  simp only [at_zero,one,zero_div,add_zero,one_pow,mul_one] at h
  rw [← h]
  exact Nat.cast_le.mpr (validate_sound ok 0 hn)

#print axioms scalar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Moments
