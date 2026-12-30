import SignLogCapLowerPending2752
/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched codeBase)
open LowerFrames (seekPC)
open LogHeads (appendPC)
open TopHash (Space stored slot start parent)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

variable {l : Layer} {s : MachineState} {m n : Nat}

theorem fields (l : Layer) (t : MachineState) (x : Word) :
    (pending l t).getMem x =
       if x = slot t + 24 then
         replaceWord32 (replaceWord32 (t.getMem (slot t + 24)) 0
           ((TopHash.residue (TopHash.modulus t) (t.getReg .x13) (t.getReg .x14)).truncate 32))
           1 ((0 : Word).truncate 32)
       else if x = slot t + 16 then
         replaceWord32 (replaceWord32 (t.getMem (slot t + 16)) 0
           ((t.getReg .x17).truncate 32)) 1 ((t.getReg .x18).truncate 32)
       else if x = slot t + 8 then t.getReg .x15
       else if x = slot t then t.getReg .x13
       else t.getMem x := by
  change (stored t (codeBase l)).getMem x = _
  simp only [stored,SymState.toState_getMem,TopHash.store.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,UnOp.eval,BinOp.eval,BitVec.add_zero]
  rfl

theorem away (l : Layer) (h : Space s) (x : Word)
    (hx : x.toNat < (slot s).toNat ∨ (slot s).toNat + 32 ≤ x.toNat) :
    (pending l s).getMem x = s.getMem x := by
  have room := h.dest.hi
  have size : MEMORY_BYTES < 2^64 := by decide
  have sep (d : Word) (hd : d.toNat < 32) : x ≠ slot s + d := by
    intro e
    rw [e,BitVec.toNat_add_of_lt (by omega)] at hx
    omega
  rw [fields,if_neg (sep _ (by decide)),if_neg (sep _ (by decide)),
    if_neg (sep _ (by decide)),if_neg (by rintro rfl; omega)]

theorem node (l : Layer) (h : Space s) :
    LogHeads.Append.pointer (pending l s) ((pending l s).getReg .x4) = start s ∧
    LogHeads.Append.parent (pending l s) = parent s := by
  have before := h.nodeBefore
  have small := h.dest.hi
  have size : MEMORY_BYTES < 2^64 := by decide
  have here := TopSeek.word_eq_getWord32 h.nodeFrame.align (pending l s)
  constructor
  · have eq := here 0
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,
      BitVec.add_zero,away l h _ (.inl (by omega))] at eq
    exact eq.symm
  · have eq := here 20
    have gap : (s.getReg .x4 + 16).toNat < (slot s).toNat := by
      rw [BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 16 < 2^64; omega)]
      change (s.getReg .x4).toNat + 16 < _
      omega
    change (extractWord32 ((pending l s).getMem (s.getReg .x4 + 16)) 1).zeroExtend 64 =
      ((pending l s).getWord32 (s.getReg .x4 + 20)).zeroExtend 64 at eq
    rw [away l h _ (.inl gap)] at eq
    exact eq.symm

#print axioms fields
#print axioms away
#print axioms node
end Alias29.U2752.OwnerMatched.Meter
