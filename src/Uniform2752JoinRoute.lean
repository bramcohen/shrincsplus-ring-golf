import SignRouteBatchBridge

/-! The choice mask walks a heap route that stays inside the installed
frames. The short and long HT1 routes use different leaf indices. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

def key (p : Place) (l : Layer) := Lower.route (lower l) (row p l)

def dest (p : Place) (l : Layer) (j n : Nat) :=
  j * 2^(n+1) + key p l % 2^(n+1)

variable {p : Place} {l : Layer} {j n : Nat}

theorem route_start (p : Place) (l : Layer) :
    dest p l 1 (depth p l) < LowerFrames.count l ∧
    depth p l < 64 ∧ key p l < 2^64 := by
  have := p.1.isLt
  have := p.2.1.isLt
  have := p.2.2.1.isLt
  by_cases cond : p.2.1.val < 960 <;> cases l <;> simp only [cond,↓reduceIte,dest,key,depth,lower,row,Lower.depth,Lower.route,Lower.byLayer,
    LowerFrames.count,LowerFrames.choose]
  all_goals omega

theorem pair_room (bound : dest p l j n < LowerFrames.count l) :
    2*j+1 < LowerFrames.count l := by
  have size : j*2 ≤ j*2^(n+1) :=
    Nat.mul_le_mul_left j (by rw [Nat.pow_succ];have := Nat.two_pow_pos n;omega)
  have even : LowerFrames.count l%2 = 0 := by cases l <;> decide
  unfold dest at bound
  omega

theorem route_next (p : Place) (l : Layer) (j n : Nat) :
    dest p l (2*j + key p l / 2^(n+1) % 2) n = dest p l j (n+1) := by
  unfold dest
  rw [Nat.pow_succ 2 (n+1),Nat.mod_mul,Nat.add_mul,Nat.mul_comm 2 j,
    Nat.mul_assoc j 2,Nat.mul_comm 2 (2^(n+1)),Nat.mul_comm (_ % 2) (2^(n+1))]
  omega

private theorem and_bit (x n : Nat) : (x &&& 2^n) = 0 ↔ x / 2^n % 2 = 0 := by
  have d : (x &&& 2^n) / 2^n = x / 2^n % 2 := by
    rw [Nat.and_div_two_pow,Nat.div_self (Nat.two_pow_pos n),Nat.and_one_is_mod]
  have m : (x &&& 2^n) % 2^n = 0 := by
    rw [Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero]
  have e := Nat.mod_add_div (x &&& 2^n) (2^n)
  constructor
  · intro h;rw [← d,h,Nat.zero_div]
  · intro h;rw [d,h,m,Nat.mul_zero] at e;exact e.symm

theorem route_bit (le : n ≤ depth p l) :
    Lower.bit (lower l) (row p l) n = 0 ↔ key p l / 2^n % 2 = 0 := by
  have h := route_start p l
  have b : 2^n < (2:Nat)^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have small : Lower.route (lower l) (row p l) < 2^64 := h.2.2
  rw [← BitVec.toNat_inj,Lower.bit,BitVec.toNat_and,HT3.word,HT3.word,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt b]
  exact and_bit (key p l) n

#print axioms route_bit
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
