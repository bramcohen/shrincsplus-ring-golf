import Alias29FieldWide
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 120000

def Lane (x y : Word) (n : Nat) := x.toNat = n / 2^48 ∧ y.toNat = n % 2^48
def combine (x y : Word) := y ||| (rv64_remu x 1445 <<< (48 : Nat))
theorem combineNat {x y : Word} {n : Nat} (h : Lane x y n) :
    (combine x y).toNat = n % (1445*2^48) := by
  have hx : (rv64_remu x 1445).toNat = n / 2^48 % 1445 := by rw [←h.1];rfl
  have hl : (rv64_remu x 1445).toNat*2^48 < 2^64 := by rw [hx];omega
  have hy : y.toNat < 2^48 := by rw [h.2];omega
  rw [combine,BitVec.or_comm,joinNat _ _ _ hl hy,hx,h.2,Nat.mul_comm 1445, Nat.mod_mul,Nat.mul_comm,Nat.add_comm]

theorem nextLane {x y : Word} {n : Nat} (h : Lane x y n) :
    Lane (rv64_divu x 1445) (rv64_divu (combine x y) 1445) (n/1445) := by
  constructor
  · change x.toNat / 1445 = _
    rw [h.1,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm (2^48)]
  · change (combine x y).toNat / 1445 = _
    rw [combineNat h,Nat.mod_mul_right_div_self]

theorem digitLane {x y : Word} {n : Nat} (h : Lane x y n) :
    (rv64_remu (combine x y) 1445).toNat = n%1445 := by
  change (combine x y).toNat % 1445 = _
  rw [combineNat h,Nat.mod_mul_right_mod]

theorem doneLane {x y : Word} {n : Nat} (h : Lane x y (n/1445/1445/1445/1445/1445))
    (hn : n < 2^96) : y.toNat = n/1445/1445/1445/1445/1445 :=
  h.2.trans (Nat.mod_eq_of_lt (by omega))

def limbW (s : MachineState) := s.getMem 4176 >>> (2 : Nat)
def limbZ (s : MachineState) := s.getMem 4184 >>> (1 : Nat)
def pair (s : MachineState) := wide (rv64_remu (limbW s) radix) (rv64_remu (limbZ s) radix)
def mid (s : MachineState) :=
  (limbW s).toNat%274941996890625 + (limbZ s).toNat%274941996890625*274941996890625
theorem midSmall (s : MachineState) : mid s < 2^96 := by unfold mid;omega
theorem initialLane (s : MachineState) : Lane (pair s).1 (pair s).2 (mid s) :=
  wideNat _ _ (Nat.mod_lt (limbZ s).toNat (by decide : 0 < 274941996890625))
#print axioms initialLane
#print axioms nextLane
end Alias29.Images.Fields
