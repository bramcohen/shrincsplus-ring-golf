import PairWriteCode

/-! Run one full or padded RV64 block under its actual code and
cursor assumptions. In both cases exactly six words are written. -/

namespace Alias29.U2752.PairWrite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

variable {im : Image} {s t : MachineState} {tree size i p : Nat} {xs : Ends} {pad : Bool}

private theorem valid {ptr off : Word}
    (lo : ptr.toNat ≤ 0x3900) (a : ptr.toNat % 8 = 0)
    (hi : off.toNat ≤ 64) (b : off.toNat % 8 = 0) :
    accessValid (ptr + off) 8 = true := by
  apply accessValid_of_nat
  all_goals rw [BitVec.toNat_add, Nat.mod_eq_of_lt (show ptr.toNat + off.toNat < 2^64 by omega)]
  · unfold MEMORY_BYTES
    omega
  · omega

theorem steps (hc : CodeAt im s.pc (block pad)) (hi : i < 20) (hp : p < 10)
    (cursor : Cursor s i p) :
    Steps im s (fee pad) (fee pad) (written s pad) := by
  have read {off : Word} := @valid (src i 0) off
    (by rw [src, bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [src, bv_ofNat_toNat_of_lt (by omega)]; omega)
  have store {off : Word} := @valid (dst p 0) off
    (by rw [dst, bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [dst, bv_ofNat_toNat_of_lt (by omega)]; omega)
  cases pad with
  | false =>
    have ok : fullRun.res.obligs s := by
      simp only [Result.obligs, fullRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        cursor.fromPtr, cursor.toPtr]
      repeat' apply And.intro
      all_goals first | apply store <;> decide | apply read <;> decide
    have run := symRun_reloc fullRun rfl hc s rfl ok
    rw [show fullRun.res.pc.eval s = 0x1000#64 + 60#64 by rfl, bv_reloc_pc0] at run
    exact run
  | true =>
    have ok : padRun.res.obligs s := by
      simp only [Result.obligs, padRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        cursor.fromPtr, cursor.toPtr]
      repeat' apply And.intro
      all_goals first | apply store <;> decide | apply read <;> decide
    have run := symRun_reloc padRun rfl hc s rfl ok
    rw [show padRun.res.pc.eval s = 0x1000#64 + 52#64 by rfl, bv_reloc_pc0] at run
    exact run

theorem regs (s : MachineState) (pad : Bool) :
    RegsPreserved clobber s (written s pad) := by
  cases pad
  · exact SymState.regsPreserved (st := fullRun.res.st) rfl s _
  · exact SymState.regsPreserved (st := padRun.res.st) rfl s _

theorem next (cursor : Cursor s i p) (pad : Bool) :
    Cursor (written s pad) (i + takeCount pad) (p+1) := by
  constructor
  · have inc : (written s pad).getReg .x20 =
        s.getReg .x20 + BitVec.ofNat 64 (16 * takeCount pad) := by cases pad <;> rfl
    rw [inc, cursor.fromPtr, src, src, bv_ofNat_add]
    congr 1
    omega
  · have inc : (written s pad).getReg .x21 = s.getReg .x21 + BitVec.ofNat 64 72 :=
      by cases pad <;> rfl
    rw [inc, cursor.toPtr, dst, dst, bv_ofNat_add]
    congr 1
  · have shift : (written s pad).getReg .x22 = s.getReg .x22 >>> takeCount pad :=
      by cases pad <;> rfl
    rw [shift, regs s pad .x24 (by decide), BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, cursor.mask, pow_add, Nat.div_div_eq_div_mul]

private theorem dst_off (p d : Nat) : dst p 0 + BitVec.ofNat 64 d = dst p d :=
  bv_ofNat_add _ _

private theorem src_off (i j d : Nat) :
    src i 0 + BitVec.ofNat 64 (16*j + d) = src (i+j) d := by
  rw [src, src, bv_ofNat_add]
  congr 1
  omega

theorem writes (bank : Bank s tree xs size) (cursor : Cursor s i p)
    (lim : i + takeCount pad ≤ size) (w : Word) :
    let val := word tree (xs i) (right xs i pad)
    (written s pad).getMem w =
      if w = dst p 64 then val 64 else if w = dst p 56 then val 56
      else if w = dst p 48 then val 48 else if w = dst p 40 then val 40
      else if w = dst p 16 then val 16 else if w = dst p 0 then val 0
      else s.getMem w := by
  have mask := mask_word bank cursor lim
  have here : i < size := by unfold takeCount at lim; split at lim <;> omega
  cases pad
  · have there : i+1 < size := lim
    change (s.getReg .x22 &&& 3#64) <<< (41 : Nat) = _ at mask
    simp only [written, Bool.false_eq_true, if_false, SymState.toState_getMem, fullRun.res,
      memEval, Addr.eval, E.eval, BinOp.eval, cursor.fromPtr, cursor.toPtr]
    rw [dst_off p 64, dst_off p 56, dst_off p 48, dst_off p 40, dst_off p 16, dst_off p 0,
      src_off i 1 8, src_off i 1 0, src_off i 0 8, Nat.add_zero i, bank.lo i here, bank.mid i here,
      bank.lo _ there, bank.mid _ there, bank.treeWord,
      show (41#64).toNat % 64 = 41 by rfl, mask]
    rfl
  · change (s.getReg .x22 &&& 1#64) <<< (41 : Nat) = _ at mask
    simp only [written, if_true, SymState.toState_getMem, padRun.res, memEval, Addr.eval,
      E.eval, BinOp.eval, cursor.fromPtr, cursor.toPtr]
    rw [dst_off p 64, dst_off p 56, dst_off p 48, dst_off p 40, dst_off p 16, dst_off p 0,
      src_off i 0 8, Nat.add_zero i, bank.lo i here, bank.mid i here, bank.treeWord,
      show (41#64).toNat % 64 = 41 by rfl, mask]
    simp only [word, show right xs i true = 0 by rfl,
      show (0 : Node).extractLsb' 64 64 = 0#64 by decide,
      show (0 : Node).extractLsb' 0 64 = 0#64 by decide]

theorem stored (bank : Bank s tree xs size) (cursor : Cursor s i p)
    (hp : p < 10) (lim : i + takeCount pad ≤ size) :
    Stored (written s pad) p tree (xs i) (right xs i pad) := by
  have eq {a b : Nat} (ha : a ≤ 64) (hb : b ≤ 64) : dst p a = dst p b ↔ a = b := by
    rw [← BitVec.toNat_inj, dst, dst, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  intro d hd
  rw [writes bank cursor lim]
  simp [fixed] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [eq, Nat.reduceEqDiff, if_neg, if_true]

theorem frame (bank : Bank s tree xs size) (cursor : Cursor s i p)
    (lim : i + takeCount pad ≤ size) : Frame s (written s pad) p (p+1) := by
  refine ⟨regs s pad, ?_⟩
  intro w keep
  have ne := keep p le_rfl (by omega)
  rw [writes bank cursor lim]
  rw [if_neg (ne 64 (by decide)), if_neg (ne 56 (by decide)), if_neg (ne 48 (by decide)),
      if_neg (ne 40 (by decide)), if_neg (ne 16 (by decide)), if_neg (ne 0 (by decide))]

#print axioms steps
#print axioms next
#print axioms writes
#print axioms stored
#print axioms frame
end Alias29.U2752.PairWrite
