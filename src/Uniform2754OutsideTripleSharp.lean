import Uniform2754OutsideTripleAgeWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Finset
noncomputable section
set_option maxHeartbeats 1400000

def tailFee (q : ℕ) := G (rate q 1)
def headFee (q : ℕ) := F (rate q 1)

theorem shifts {q : ℕ} (hq : 0 < q) {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    tailFee q (a+k) * tailFee q b ≤ tailFee q a * tailFee q (b+k) := by
  unfold tailFee
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc b,Gstep (by decide) hq,Gstep (by decide) hq,
      mul_right_comm,←mul_assoc]
    have t : (1:ℚ) ≤ (q:ℚ)/1 := by rw [div_one]; exact_mod_cast hq
    exact mul_le_mul ih (Historical.ratioMono _ t (Nat.add_le_add_right h k))
      (by positivity) (mul_nonneg (Gpos ..).le (Gpos ..).le)

theorem midpoint {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    tailFee q (a+b)^2 ≤ tailFee q (2*a) * tailFee q (2*b) := by
  rw [pow_two]
  rcases le_total a b with l|l
  · have h := shifts hq (by omega : 2*a ≤ a+b) (b-a)
    rw [show 2*a+(b-a)=a+b by omega,show a+b+(b-a)=2*b by omega] at h
    exact h
  have h := shifts hq (by omega : 2*b ≤ a+b) (a-b)
  rw [show 2*b+(a-b)=a+b by omega,show a+b+(a-b)=2*a by omega,mul_comm (tailFee q (2*b))] at h
  exact h

theorem quarter {q : ℕ} (hq : 0 < q) (m n : ℕ) :
    tailFee q (3*m+n)^4 ≤ tailFee q (4*m)^3 * tailFee q (4*n) := by
  have a := midpoint hq (2*m) (m+n)
  have b := midpoint hq (2*m) (2*n)
  rw [show 2*m+(m+n)=3*m+n by omega,show 2*(2*m)=4*m by omega,
    show 2*(m+n)=2*m+2*n by omega] at a
  rw [show 2*(2*m)=4*m by omega,show 2*(2*n)=4*n by omega] at b
  rw [show 4=2*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) a 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq (by ring)

def sharpFee (q d r : ℕ) : ℚ := (q:ℚ)^(4*d) * headFee q (4*d) * tailFee q (4*r)

theorem sharpSlot {q : ℕ} (hq : 0 < q) (d m n : ℕ) :
    ((q:ℚ)+3*m+n)^(16*d) ≤ ((q:ℚ)^(4*d) * headFee q (4*d))^4 *
      tailFee q (4*m)^3 * tailFee q (4*n) := by
  have e : (q:ℚ)+3*m+n = q * rate q 1 (3*m+n) := by
    unfold rate
    push_cast
    field_simp
    ring
  rw [e,show 16*d=4*d*4 by omega,pow_mul,mul_pow (q:ℚ)]
  have b := mul_le_mul_of_nonneg_left (atSlot q 1 (4*d) (3*m+n))
    (by positivity : (0:ℚ) ≤ q^(4*d))
  rw [←mul_assoc] at b
  apply (pow_le_pow_left₀ (by unfold rate; positivity) b 4).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (quarter hq m n)
    (by positivity : (0:ℚ) ≤ ((q:ℚ)^(4*d)*headFee q (4*d))^4)).trans_eq (mul_assoc ..).symm

#print axioms sharpSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
