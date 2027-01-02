import VerifierLeafPacket

/-! The dynamic right shift extracts exactly three bits because the
live mask is bounded by the number of saved endpoints. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000
open Alias29.Images.FieldTree (hiMaskOf)
open Alias29.Images.Dp (bv_shl_ofNat_eq)

private theorem lastThree (m i : Nat) (bound : m < 2^(i+3)) :
    m / 2^i = m / 2^i % 2 + 2*(m / 2^(i+1) % 2) + 4*(m / 2^(i+2) % 2) := by
  have small : m / 2^i < 8 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm]
    rw [pow_add] at bound
    exact bound
  rw [pow_add,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  generalize m / 2^i = v at small ⊢
  interval_cases v <;> decide

variable {s u : MachineState} {l : Fin 4} {xs : Ends} {k : Fin 4} {sig : Wire.Sig2752 k}

theorem Entry.lastMask (e : Entry s u l xs) (sig : Wire.Sig2752 k) :
    u.getReg .x24 >>> (((u.getReg .x25) + 18446744073709551613#64).toNat % 64) =
      BitVec.ofNat 64 (hiMaskOf (packet s sig l xs).nodes) := by
  have shift : ∀ j : Fin 4,
      ((BitVec.ofNat 64 (first j + 3) + 18446744073709551613#64).toNat % 64) = first j :=
    by decide +kernel
  apply BitVec.eq_of_toNat_eq
  rw [e.pos,shift,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Packet.mask_lt _).trans (by decide)),Packet.mask_eq,lastThree _ _ e.mask,
    e.bank.bit _ (by omega),e.bank.bit _ (by omega),e.bank.bit _ (by omega)]
  rfl

private theorem assemble (n i f m : Nat) (hn : n < 8) (hi : i < 4) (hf : f < 4096)
    (hm : m < 8) :
    (((BitVec.ofNat 64 n <<< (33 : Nat)) ||| (BitVec.ofNat 64 i <<< (12 : Nat)) |||
      (BitVec.ofNat 64 f <<< (16 : Nat))) + 256#64) ||| (BitVec.ofNat 64 m <<< (40 : Nat)) =
    BitVec.ofNat 64 (256+i*2^12+f*2^16+n*2^33+m*2^40) := by
  rw [BitVec.or_assoc,BitVec.or_comm (BitVec.ofNat 64 n <<< (33:Nat)),
    bv_shl_ofNat_eq i 12 (by decide) (by omega),
    bv_or_shift_eq_add (k := 16) (a := i*2^12) (b := f) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 33) (a := i*2^12 + f*2^16) (b := n) (by omega) (by decide) (by omega),
    show 256#64 = BitVec.ofNat 64 256 from rfl,← BitVec.ofNat_add,
    bv_or_shift_eq_add (k := 40) (a := i*2^12+f*2^16+n*2^33+256) (b := m)
      (by omega) (by decide) (by omega)]
  apply congrArg (BitVec.ofNat 64)
  omega

def nonceWord (u : MachineState) : Word :=
  u.getMem ((u.getReg .x1 <<< (5 : Nat)) + 12448#64)

theorem Entry.nonce (e : Entry s u l xs) (fields : FixedWire.Fields u sig) :
    nonceWord u = BitVec.ofNat 64 (sig.leafNonce l).val := by
  have addr : ∀ j : Fin 4, (BitVec.ofNat 64 j.val <<< (5 : Nat)) + 12448#64 =
      Combine.slot 0x30a0 j.val := by decide +kernel
  rw [nonceWord,e.layerWord,addr,← fields.nonce,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Entry.head (e : Entry s u l xs) (fields : FixedWire.Fields u sig) :
    (start u).getMem 4096 = (packet s sig l xs).input 0 := by
  change (((nonceWord u <<< (33 : Nat)) ||| (u.getReg .x1 <<< (12 : Nat)) |||
      (u.getReg .x26 <<< (16 : Nat))) + 256#64) |||
    ((u.getReg .x24 >>> (((u.getReg .x25) + 18446744073709551613#64).toNat % 64)) <<< (40 : Nat)) = _
  rw [e.nonce fields,e.layerWord,e.leaf,e.lastMask sig,Packet.input_head]
  have bv : LayerDraw.leaf s l = BitVec.ofNat 64 (LayerDraw.leaf s l).toNat := by simp
  conv_lhs => rw [bv]
  have eq : (packet s sig l xs).leaf % 4096 = (LayerDraw.leaf s l).toNat :=
    Nat.mod_eq_of_lt e.bound
  rw [Packet.head,eq]
  exact assemble _ _ _ _ (packet s sig l xs).nonce_lt l.isLt e.bound (packet s sig l xs).mask_lt

end Alias29.U2752.Verifier.Leaf
