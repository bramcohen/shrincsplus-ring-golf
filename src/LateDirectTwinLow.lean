import LateDirectLowGrid
import LateDirectTwinRun
import LateDirectSliceRead
import LateDirectTwin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
open _root_.Uniform2754.LateProduct.Fast _root_.Alias29.Radix
noncomputable section
set_option maxHeartbeats 2600000

theorem atPower (R x t : ℕ) : unpack R x t = x / R^t % R := by
  induction t generalizing x with
  | zero => simp [unpack]
  | succ t ih => rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']

theorem times (x y : ℕ) : Bank.Run.times x y = x*y := by
  cases x <;> simp [Bank.Run.times] <;> rfl

variable {L : List Packed.Pair} {n m k d e Z bits C R B u b : ℕ}

theorem coefficient (len : L.length ≤ n) (ed : e ≤ d) (dn : d ≤ n) (dm : d < m)
    (cap : Packed.value L 1 1 < 2^bits)
    (value : Z = Packed.value L ((2^bits)^(m+1)) ((2^bits)^m)) :
    Bank.Run.digit Z bits (m*d+e) =
      Packed.packed L n / Packed.base L ^ slot n d e % Packed.base L := by
  rw [Bank.Run.digit,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    pow_mul,←atPower,value,LowGrid.read L len ed dn dm cap,atPower]
  rfl

theorem digit_bound (Z bits t : ℕ) : Bank.Run.digit Z bits t ≤ 2^bits := by
  rw [Bank.Run.digit,Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_lt _ (by positivity)).le

theorem row (L : List Packed.Pair) (u b n k m : ℕ) (H : ℕ → ℕ → ℕ) :
    triangle u b n k L m H =
      total (fun d => (den u b ^ (n-d) * (16*Paths.radix b)^(n-(k+d))) *
        total (fun e => (Packed.packed L n / Packed.base L ^ slot n d e % Packed.base L) *
          H e (d-e)) (d+1)) (min (n+1) m) := by
  simp only [triangle,total_eq,times_eq,Packed.bump,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e he => ?_
  have ed := Nat.le_of_lt_succ (Finset.mem_range.mp he)
  rw [Nat.add_assoc k e,Nat.add_sub_of_le ed]
  ac_rfl

theorem low (L : List Packed.Pair) (len : L.length ≤ n) (cap : Packed.value L 1 1 < 2^bits)
    (value : Z = Packed.value L ((2^bits)^(m+1)) ((2^bits)^m))
    (hd : 0 < den u b) (ha : 0 < 16*Paths.radix b)
    (P H G : ℕ → ℕ → ℕ)
    (h : ∀ d ≤ n, d < m → ∀ e ≤ d, Twin C R B (P d e) (H e (d-e)) (G e (d-e))) :
    Twin C R (Bank.Run.budget (den u b) (16*Paths.radix b) n bits B)
      (Bank.Run.low (den u b) (16*Paths.radix b) n k m bits Z P)
      (triangle u b n k L m H) (triangle u b n k L m G) := by
  simp only [Bank.Run.low,Bank.Run.arg_eq,total_eq_run,times,row,Bank.Run.budget]
  refine widen (sum ?_) (Nat.mul_le_mul_right _ (min_le_left _ _))
  intro d lt
  have dn := Nat.le_of_lt_succ (lt_min_iff.mp lt).1
  have dm := (lt_min_iff.mp lt).2
  have r := Nat.mul_le_mul (Nat.pow_le_pow_right hd (Nat.sub_le n d))
    (Nat.pow_le_pow_right ha (Nat.sub_le n (k+d)))
  refine widen (mul (sum ?_) _) (Nat.mul_le_mul r
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ dn)))
  intro e lt
  have ed := Nat.le_of_lt_succ lt
  rw [← coefficient len ed dn dm cap value]
  exact ((h d dn dm e ed).mul _).widen (Nat.mul_le_mul_right B (digit_bound Z bits _))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
