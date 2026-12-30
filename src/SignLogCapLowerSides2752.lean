import SignLogCapLowerReadSite2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LogHeads.Append (pointer)
open LowerFrames (base addr_nat count_le w)
variable {l : Layer} {s : MachineState} {i step : Nat}

def supplier (i step : Nat) := 2*i + step%2
def partner (i step : Nat) := 2*i + 1 - step%2

theorem side_eq (small : step < 2^64) : TopSeek.side (w step) = w (step%2) := by
  apply BitVec.eq_of_toNat_eq
  rw [TopSeek.side,BitVec.toNat_and,bv_ofNat_toNat_of_lt small,
    bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.and_one_is_mod _

theorem next_addr (i : Nat) : addr (2*i) + 64 = addr (2*i+1) := by
  rw [show addr (2*i)+64 = w (base (2*i)+64) from bv_ofNat_add _ _]
  rw [show base (2*i)+64 = base (2*i+1) by unfold base; omega]
  rfl

theorem partner_addr (inner : i < count l/2) (step : Nat) :
    addr (supplier i step) ^^^ 64 = addr (partner i step) := by
  have hi := count_le l
  have even : addr (2*i) ^^^ 64 = addr (2*i+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor,addr_nat (by omega),addr_nat (by omega)]
    change base (2*i) ^^^ 64 = base (2*i+1)
    have low : (base (2*i) ^^^ 64) % 2^7 = 64 := by
      rw [Nat.xor_mod_two_pow,show base (2*i) % 2^7 = 0 by unfold base; omega]
      decide
    have high : (base (2*i) ^^^ 64) >>> 7 = base (2*i) >>> 7 := by
      rw [Nat.shiftRight_xor_distrib,show (64 : Nat) >>> 7 = 0 by decide,Nat.xor_zero]
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at high
    unfold base at *
    omega
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with e|e
  · simpa only [supplier,partner,e,Nat.add_zero,Nat.sub_zero] using even
  · rw [supplier,partner,e,Nat.add_sub_cancel,← even,BitVec.xor_assoc,
      BitVec.xor_self,BitVec.xor_zero]

theorem child_addrs (left : TopSeek.field s 16 = addr (2*i))
    (idx : TopSeek.field s 24 = w step) (small : step < 2^64) :
    TopSeek.draw s = addr (supplier i step) ∧ TopSeek.other s = addr (partner i step) := by
  rw [TopSeek.draw,TopSeek.other,TopSeek.offset,idx,side_eq small,left,supplier,partner]
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with e|e
  · rw [e,show w 0 <<< (6 : Nat) = 0#64 by decide,
      show 0#64 ^^^ (64 : Word) = 64 by decide,BitVec.add_zero,next_addr]
    exact ⟨rfl,rfl⟩
  · rw [e,show w 1 <<< (6 : Nat) = 64 by decide,BitVec.xor_self,BitVec.add_zero,
      next_addr,Nat.add_sub_cancel]
    exact ⟨rfl,rfl⟩

#print axioms partner_addr
#print axioms child_addrs
end Alias29.U2752.LogHeap.Meter
