import FlowBins
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

-- Clearing the interpolation denominator never needs more than 52 digits.
def weightBase (m : ℕ) : ℤ := 255*10^m
def anchor (m j : ℕ) : ℤ := 255*9^j*10^(m-j)
def cents (m i : ℕ) : ℤ := i*10^m
def numerator (m i j d : ℕ) : ℤ :=
  (if d=j then 10*cents m i - 9*anchor m j else 0) +
  (if d=j+1 then 9*anchor m j - 9*cents m i else 0)

theorem anchorExact (m j : ℕ) (h : j ≤ m) :
    (anchor m j:ℚ) = weightBase m * rho^j := by
  simp only [anchor,weightBase,rho,div_pow]
  push_cast
  have e : (10:ℚ)^m = 10^j*10^(m-j) := by rw [←pow_add,Nat.add_sub_of_le h]
  rw [e]
  field_simp

theorem centsExact (m i : ℕ) :
    (cents m i : ℚ) = weightBase m * (i/255:ℚ) := by
  simp only [cents,weightBase]
  push_cast
  ring

theorem recover (m i d : ℕ) (k : Knot) (h : k.j ≤ m) (v : k.val=i/255) :
    (numerator m i k.j d : ℚ) = weightBase m * jump (some k) d := by
  have a := congrArg (fun x : ℚ => (weightBase m : ℚ)*x) v
  simp only [Knot.val,pow_succ,rho] at a
  simp only [numerator,jump,Int.cast_add,apply_ite (fun z : ℤ => (z:ℚ)),Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,Int.cast_zero,centsExact,anchorExact _ _ h,pow_succ,rho]
  split_ifs <;> linarith

def coefficient (m i d : ℕ) : ℤ :=
  match locate (i/255:ℚ) with
  | none => 0
  | some k => numerator m i k.j d

theorem coefficientExact (m i d : ℕ) (h : 52 ≤ m) :
    (coefficient m i d : ℚ) = weightBase m * jump (locate (i/255:ℚ)) d := by
  rw [coefficient,locate]
  by_cases z : 1/255 ≤ (i/255:ℚ) ∧ (i/255:ℚ) ≤ 1
  · rw [dif_pos z]
    exact recover _ _ _ _ ((bracketLimit z.1 z.2).trans h) (bracketVal z.1 z.2)
  · rw [dif_neg z]; simp [jump]

def dot (a : ℕ → ℤ) (m d : ℕ) : ℤ :=
  ∑ i ∈ range 256, a i * coefficient m i d

theorem dotExact (a : ℕ → ℤ) (m d : ℕ) (h : 52 ≤ m) :
    (dot a m d:ℚ) = weightBase m *
      ∑ i ∈ range 256, (a i:ℚ) * jump (locate (i/255:ℚ)) d := by
  rw [dot,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,coefficientExact _ _ _ h]
  ring

theorem dotTotal (a : ℕ → ℤ) (m : ℕ) (h : 52 ≤ m) :
    (∑ d ∈ range 54, dot a m d : ℤ) = ∑ i ∈ range 256, a i * cents m i := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_sum,Int.cast_sum]
  simp_rw [dotExact a _ _ h]
  rw [←mul_sum,sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [←mul_sum,jumpSum (Nat.le_of_lt_succ (mem_range.mp hi)),Int.cast_mul,centsExact]
  ring

#print axioms dotTotal
end
end Short2755.Primary.Trio.Track.Block.Flow
