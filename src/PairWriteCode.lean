import Alias29StartBase
namespace Alias29.U2752.PairWrite
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
abbrev Node := BitVec 129
abbrev Ends := Nat → Node
def high (x : Node) : Nat := if x.getLsbD 128 then 1 else 0
def src (i off : Nat) : Word := BitVec.ofNat 64 (0x1610 + 16*i + off)
def dst (p off : Nat) : Word := BitVec.ofNat 64 (0x3600 + 72*p + off)
structure Bank (s : MachineState) (tree : Nat) (xs : Ends) (size : Nat) : Prop where
 treeWord : s.getReg .x14 = BitVec.ofNat 64 tree
 lo : ∀ i < size, s.getMem (src i 0) = (xs i).extractLsb' 0 64
 mid : ∀ i < size, s.getMem (src i 8) = (xs i).extractLsb' 64 64
 bit : ∀ i < size, (s.getReg .x24).toNat / 2^i % 2 = high (xs i)
structure Cursor (s : MachineState) (i p : Nat) : Prop where
 fromPtr : s.getReg .x20 = src i 0
 toPtr : s.getReg .x21 = dst p 0
 mask : (s.getReg .x22).toNat = (s.getReg .x24).toNat / 2^i
def fixed : List Nat := [0, 16, 40, 48, 56, 64]
def word (tree : Nat) (x y : Node) : Nat → Word
 | 0 => BitVec.ofNat 64 ((high x + 2 * high y) * 2^41)
 | 16 => BitVec.ofNat 64 tree
 | 40 => x.extractLsb' 0 64
 | 48 => x.extractLsb' 64 64
 | 56 => y.extractLsb' 0 64
 | 64 => y.extractLsb' 64 64
 | _ => 0
def Stored (s : MachineState) (p tree : Nat) (x y : Node) :=
 ∀ off ∈ fixed, s.getMem (dst p off) = word tree x y off
def clobber : List Reg := [.x17, .x18, .x19, .x20, .x21, .x22, .x23, .x28]
structure Frame (s t : MachineState) (first stop : Nat) : Prop where
 regs : RegsPreserved clobber s t
 mem : ∀ w, (∀ p, first ≤ p → p < stop → ∀ off ∈ fixed, w ≠ dst p off) →
  t.getMem w = s.getMem w
def takeCount (pad : Bool) : Nat := if pad then 1 else 2
def fee (pad : Bool) : Nat := if pad then 13 else 15
def right (xs : Ends) (i : Nat) (pad : Bool) : Node := if pad then 0 else xs (i+1)
def setup : List (BitVec 32) := [
 0x00001a37, 0x610a0a13, 0x00003ab7, 0x600a8a93, 0x000c0b13]
def full : List (BitVec 32) := [
 0x000a3883, 0x008a3903, 0x010a3983, 0x018a3b83, 0x003b7e13,
 0x029e1e13, 0x01cab023, 0x00eab823, 0x031ab423, 0x032ab823,
 0x033abc23, 0x057ab023, 0x020a0a13, 0x048a8a93, 0x002b5b13]
def padded : List (BitVec 32) := [
 0x000a3883, 0x008a3903, 0x001b7e13, 0x029e1e13, 0x01cab023,
 0x00eab823, 0x031ab423, 0x032ab823, 0x020abc23, 0x040ab023,
 0x010a0a13, 0x048a8a93, 0x001b5b13]
def block (pad : Bool) := if pad then padded else full
shrincs_block initRun := symRun {} setup 0x1000#64 6
shrincs_block fullRun := symRun {} full 0x1000#64 16
shrincs_block padRun := symRun {} padded 0x1000#64 14
def written (s : MachineState) (pad : Bool) :=
 let st := if pad then padRun.res.st else fullRun.res.st
 st.toState s (s.pc + BitVec.ofNat 64 (4 * fee pad))
theorem length (pad : Bool) : (block pad).length = fee pad := by cases pad <;> rfl
variable {s : MachineState} {tree size i p : Nat} {xs : Ends} {pad : Bool}
theorem mask_word (bank : Bank s tree xs size) (cursor : Cursor s i p)
  (lim : i + takeCount pad ≤ size) :
  (s.getReg .x22 &&& (if pad then 1#64 else 3#64)) <<< (41 : Nat) =
   word tree (xs i) (right xs i pad) 0 := by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and, cursor.mask, word,
  BitVec.toNat_ofNat]
 have lo := bank.bit i (by unfold takeCount at lim; split at lim <;> omega)
 cases pad with
 | false =>
   have hi := bank.bit (i+1) (by exact lim)
   rw [pow_succ, ← Nat.div_div_eq_div_mul] at hi
   change (((s.getReg .x24).toNat / 2^i &&& (2^2 - 1)) * 2^41) % 2^64 =
    (high (xs i) + 2 * high (xs (i+1))) * 2^41 % 2^64
   rw [Nat.and_two_pow_sub_one_eq_mod]
   omega
 | true =>
   rw [show right xs i true = 0 by rfl, show high 0 = 0 by decide]
   rw [show (if true then 1#64 else 3#64).toNat = 2^1 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
   simp [lo]
#print axioms length
#print axioms mask_word
end Alias29.U2752.PairWrite
