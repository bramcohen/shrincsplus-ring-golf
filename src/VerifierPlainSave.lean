import VerifierPlainState

/-! Store the endpoint in the format read by PairWrite. The branch
after the second store reuses the incremented digit index. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite (Node src)
open LayerDraw (partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

theorem addr {i off : Nat} (hi : i < 13) (ho : off ≤ 8) :
    (src i off).toNat = 5648 + 16*i + off := by
  unfold src
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

structure Saved (w z : MachineState) (l : Fin 4) (i : Nat) (y : Node) : Prop where
  pc : z.pc = if i+1 < (layer l.val).plain then 8936 else 9212
  ix : z.getReg .x25 = BitVec.ofNat 64 (i+1)
  lo : z.getMem (src i 0) = y.extractLsb' 0 64
  mid : z.getMem (src i 8) = y.extractLsb' 64 64
  mask : z.getReg .x24 = insert (w.getReg .x24) i y
  regs : RegsPreserved [.x5,.x6,.x24,.x25] w z
  mem : ∀ p, p ≠ src i 0 → p ≠ src i 8 → z.getMem p = w.getMem p

variable {w : MachineState} {l : Fin 4} {i : Nat} {y : Node}

private theorem valid (hi : i < 13) (ix : w.getReg .x25 = BitVec.ofNat 64 i) :
    save.res.obligs w := by
  simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ix]
  clear ix
  revert i
  decide +kernel

theorem store (hi : i < (layer l.val).plain) (pc : w.pc = 9176)
    (ix : w.getReg .x25 = BitVec.ofNat 64 i)
    (limit : w.getReg .x3 = BitVec.ofNat 64 (layer l.val).plain) (out : ChainDigit.Value w y) :
    ∃ z, Steps image w 9 9 z ∧ Saved w z l i y := by
  have cap := (size l).2
  have n := hi.trans_le cap
  have st := symRun_sound save (partAt 250 9 (by decide)) w pc (valid n ix)
  have offsets : ∀ j < 13,
      (BitVec.ofNat 64 j <<< (4 : Nat)) + 5648#64 = src j 0 ∧
      (BitVec.ofNat 64 j <<< (4 : Nat)) + 5656#64 = src j 8 ∧
      src j 0 ≠ src j 8 := by decide +kernel
  obtain ⟨lo,mid,ne⟩ := offsets i n
  have mem (p : Word) : (save.res.toState w).getMem p =
      if p = src i 8 then w.getReg .x11 else if p = src i 0 then w.getReg .x10 else w.getMem p := by
    rw [Result.toState_getMem]
    simp only [save.res,memEval,Addr.eval,E.eval,BinOp.eval,ix]
    change (if p = (BitVec.ofNat 64 i <<< (4 : Nat)) + 5656#64 then _ else
      if p = (BitVec.ofNat 64 i <<< (4 : Nat)) + 5648#64 then _ else _) = _
    rw [lo,mid]
  have inc : w.getReg .x25 + 1#64 = BitVec.ofNat 64 (i+1) := by rw [ix,BitVec.ofNat_add]
  refine ⟨_,st,⟨?_,inc,?_,?_,?_,SymState.regsPreserved (st := save.res.st) (by decide) w _,?_⟩⟩
  · change (if (w.getReg .x25 + 1#64).ult (w.getReg .x3) then (8936 : Word) else 9212) = _
    rw [inc,limit]
    apply if_congr _ rfl rfl
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  · rw [mem,if_neg ne,if_pos rfl,out.lo]
  · rw [mem,if_pos rfl,out.mid]
  · change w.getReg .x24 ||| (w.getReg .x12 <<< ((w.getReg .x25).toNat % 64)) = _
    rw [out.hi,ix,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro p a b
    rw [mem,if_neg b,if_neg a]

end Alias29.U2752.Verifier.Plain
