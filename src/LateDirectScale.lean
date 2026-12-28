import Uniform2754ChainOrderedProofNativeExtended

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Scale
open Finset Reentry.Partial _root_.Alias29.FastEnd
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Moments
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

def z8 : ℤ := 32400^58 * 2025^2 * 1020^5
def z4 : ℤ := 32400^29 * 2025 * 1020^5
def x8 (a r : ℕ) := Extra.result a r * 32400^(58-2*(a+r))
def x4 (a r : ℕ) := previous 0 a r * 32400^(29-(a+r))

theorem x8_eq {a r : ℕ} (h : a+r ≤ 29) :
    (x8 a r : ℚ) = end29 a r * z8 := by
  have e : (z8 : ℚ) = fullDen8 a r * 32400^(58-2*(a+r)) := by
    have t : (32400:ℚ)^58 = 32400^(2*(a+r)) * 32400^(58-2*(a+r)) := by
      rw [←pow_add, Nat.add_sub_of_le (by omega : 2*(a+r) ≤ 58)]
    refine Eq.trans (b := (32400:ℚ)^58 * 2025^2 * 1020^5) (by unfold z8; norm_num) ?_
    unfold fullDen8 priceDen4
    rw [t]
    ring
  have p : fullDen8 a r ≠ 0 := by unfold fullDen8 priceDen4; positivity
  rw [end29, forceIndex, forceIndex, e, ← mul_assoc, div_mul_cancel₀ _ p]
  unfold x8
  push_cast <;> rfl

theorem x4_eq {a r : ℕ} (h : a+r ≤ 29) :
    (x4 a r : ℚ) = final4 a r * z4 := by
  have e : (z4 : ℚ) = (priceDen4 (a+r)*1020^5) * 32400^(29-(a+r)) := by
    have t : (32400:ℚ)^29 = 32400^(a+r) * 32400^(29-(a+r)) := by
      rw [←pow_add,Nat.add_sub_of_le h]
    refine Eq.trans (b := (32400:ℚ)^29 * 2025 * 1020^5) (by unfold z4; norm_num) ?_
    unfold priceDen4
    rw [t]
    ring
  have p : priceDen4 (a+r)*1020^5 ≠ 0 := by unfold priceDen4; positivity
  rw [final4,e,←mul_assoc, div_mul_cancel₀ _ p]
  unfold x4
  push_cast <;> rfl

def divisor (p : Fin 44) : ℤ := 2^(36-(p.val+1))

def line (p : Fin 44) (a r : ℕ) :=
  256*x8 (a+1) r + (divisor p - 1)*(256*x8 a r + x8 a (r+1))

theorem line_eq (p : Fin 44) {a r q : ℕ} (h : a+r+q ≤ 28) :
    (line p a (r+q) : ℚ) = base29 p a r q * ((divisor p:ℚ)*256*z8) := by
  unfold line
  push_cast
  rw [x8_eq (by omega : a+1+(r+q) ≤ 29), x8_eq (by omega : a+(r+q) ≤ 29),
    x8_eq (by omega : a+(r+q+1) ≤ 29), show r+q+1=r+1+q by omega]
  unfold base29 divisor
  push_cast
  field_simp
  ring

def factor (v : ℕ × ℕ) (d q : ℕ) := (v.2 / v.1^q % v.1) * 1024^(d-q)

def denominator (p : Fin 44) (d : ℕ) := 2*1024^d*divisor p*256*z8

theorem atom (p : Fin 44) (v : ℕ × ℕ) {d a r q : ℕ} (h : a+r+d ≤ 28) (hq : q ≤ d) :
    (d.factorial:ℚ) * (factor v d q:ℚ) * (line p a (r+q):ℚ) =
      earlySlot v d q * base29 p a r q * denominator p d := by
  have e : (1024:ℚ)^d = 1024^q * 1024^(d-q) := by rw [←pow_add,Nat.add_sub_of_le hq]
  rw [line_eq p (by omega)]
  unfold factor earlySlot denominator
  push_cast
  rw [e]
  field_simp <;> ring

def numerator (p : Fin 44) (v : ℕ × ℕ) (d a r : ℕ) : ℤ :=
  2^72 * ∑ q ∈ range (d+1), (d.factorial:ℤ) * factor v d q * line p a (r+q)

theorem early_le (p : Fin 44) (P : ℕ → ℕ × ℕ) {d a r z : ℕ} (h : a+r+d ≤ 28)
    (ok : numerator p (P d) d a r ≤ (z:ℤ) * denominator p d) :
    early29 p P d a r ≤ z := by
  have pos : (0:ℚ) < denominator p d := by unfold denominator divisor z8; positivity
  apply Nat.ceil_le.mpr
  refine le_of_mul_le_mul_right ?_ pos
  have t := (Int.cast_le (R:=ℚ)).mpr ok
  unfold numerator at t
  push_cast at t
  rw [mul_assoc,sum_mul]
  refine le_trans (le_of_eq ?_) t
  congr 1
  refine sum_congr rfl fun q hq => ?_
  exact (atom p _ h (Nat.le_of_lt_succ (mem_range.mp hq))).symm

def middle (x y : ℤ) (a r : ℕ) : ℤ :=
  2^72 * (x*x4 a r + y*x4 (a+1) r)

theorem middle_le (P : ℕ → ℚ × ℚ) {d a r z : ℕ} {x y : ℤ} (h : a+r ≤ 28)
    (hx : (x:ℚ) = 4*(P d).1) (hy : (y:ℚ) = 4*(P d).2)
    (ok : middle x y a r ≤ (z:ℤ) * (4*z4)) :
    middleTable P d a r ≤ z := by
  have pos : (0:ℚ) < 4*z4 := by unfold z4; positivity
  apply Nat.ceil_le.mpr
  refine le_of_mul_le_mul_right ?_ pos
  have t := (Int.cast_le (R:=ℚ)).mpr ok
  unfold middle at t
  push_cast at t
  rw [x4_eq (by omega : a+r ≤ 29), x4_eq (by omega : a+1+r ≤ 29),hx,hy] at t
  refine le_trans (le_of_eq ?_) t
  ring

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Scale
