import SignSaveTopCode
import WordMem

/-! One `save_top` visit. Internal nodes queue the original child pointers
and replace their own pair with saved addresses. A leaf keeps its third
doubleword verbatim. -/

namespace Alias29.U2752.Signer.SaveTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

def slot (i : Nat) : Word := BitVec.ofNat 64 (0x50000 + 32*i)
def ptr (x : Word) (j : Nat) : Word := (extractWord32 x j).zeroExtend 64

/-- Only 24 aligned bytes of each selected record are read. -/
structure Source (p : Word) : Prop where
  lo : 0x80000 ≤ p.toNat
  hi : p.toNat + 24 ≤ MEMORY_BYTES
  align : p.toNat % 8 = 0

def touched : List Reg := [.x3,.x4,.x5,.x6,.x7,.x10,.x11]

variable {s : MachineState} {i : Nat} {p : Word}

theorem slot_nat (hi : i < 824) : (slot i).toNat = 327680 + 32*i :=
  Nat.mod_eq_of_lt (by omega)

theorem slot_next (i : Nat) : slot i + 32 = slot (i+1) := by
  unfold slot
  rw [show 0x50000 + 32*(i+1) = 0x50000 + 32*i + 32 by omega, BitVec.ofNat_add _ 32]
  rfl

private theorem slot_child (i : Nat) : slot i + BitVec.ofNat 64 (32*i) = slot (2*i) := by
  unfold slot
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem ptr_splice (w x : Word) (j : Nat) :
    ptr (replaceWord32 w 0 (extractWord32 x j)) 0 = ptr x j := by
  unfold ptr
  rw [(extractWord32_replaceWord32_same _ _).1]

theorem ptr_addr {a : Word} (ha : a.toNat < 2^32) : ptr a 0 = a := by
  change (a.setWidth 32).setWidth 64 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt a.isLt]

private theorem pointers_run (pc : s.pc = 0x1028) (base : s.getReg .x3 = 0x50000)
    (index : s.getReg .x4 = BitVec.ofNat 64 i) (hi : i < 824)
    (pending : ptr (s.getMem (slot i)) 0 = p) :
    ∃ u, Steps image s 3 3 u ∧ u.pc = 0x1034 ∧
      u.getReg .x3 = 0x50000 ∧ u.getReg .x4 = BitVec.ofNat 64 i ∧
      u.getReg .x5 = BitVec.ofNat 64 (32*i) ∧ u.getReg .x6 = slot i ∧ u.getReg .x7 = p ∧
      RegsPreserved touched s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have shift : s.getReg .x4 <<< (5 : Nat) = BitVec.ofNat 64 (32*i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [index, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have dest : s.getReg .x3 + (s.getReg .x4 <<< (5 : Nat)) = slot i := by
    rw [base, shift, slot, BitVec.ofNat_add]
    rfl
  have ok : pointers.res.obligs s := by
    change (s.getReg .x3 + (s.getReg .x4 <<< (5 : Nat))).toNat % 8 = 0 ∧
      accessValid (s.getReg .x3 + (s.getReg .x4 <<< (5 : Nat)) + 0) 4 = true
    rw [dest, add_zero]
    constructor
    · rw [slot_nat hi]; omega
    · apply accessValid_of_nat <;> simp [slot_nat hi, MEMORY_BYTES] <;> omega
  refine ⟨_, symRun_sound pointers read_at s pc ok, rfl, base, index, shift, dest, ?_,
    SymState.regsPreserved (st := pointers.res.st) (by decide) s _, fun _ => rfl⟩
  change ptr (s.getMem (s.getReg .x3 + (s.getReg .x4 <<< (5 : Nat)))) 0 = p
  rw [dest, pending]

private theorem transfer_ok (hi : i < 824) (src : Source p)
    (dest : s.getReg .x6 = slot i) (fromReg : s.getReg .x7 = p) :
    transfer.res.obligs s := by
  obtain ⟨lo, bound, aligned⟩ := src
  unfold MEMORY_BYTES at bound
  simp only [Result.obligs, transfer.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, dest,
    fromReg, BitVec.add_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply accessValid_of_nat | apply ne_of_apply_ne BitVec.toNat
  all_goals try simp [BitVec.toNat_add, slot_nat hi, MEMORY_BYTES]
  all_goals omega

private theorem links_ok (lo : 2 ≤ i) (hi : i < 412)
    (dest : s.getReg .x6 = slot i) (offset : s.getReg .x5 = BitVec.ofNat 64 (32*i)) :
    links.res.obligs s := by
  simp only [Result.obligs, links.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
    dest, offset, slot_child, BitVec.add_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try first | apply accessValid_of_nat | apply ne_of_apply_ne BitVec.toNat
  all_goals simp [BitVec.toNat_add, slot_nat (show i < 824 by omega),
    slot_nat (show 2*i < 824 by omega), MEMORY_BYTES]
  all_goals omega

/-- The three LD/SD pairs, then the unsigned test at index 412. -/
private theorem transfer_run (pc : s.pc = 0x1034)
    (idx : s.getReg .x4 = BitVec.ofNat 64 i) (hi : i < 824) (src : Source p)
    (dest : s.getReg .x6 = slot i) (fromReg : s.getReg .x7 = p) :
    ∃ u, Steps image s 8 8 u ∧ u.pc = (if i < 412 then 0x1054 else 0x1070) ∧
      u.getReg .x3 = s.getReg .x3 ∧ u.getReg .x4 = BitVec.ofNat 64 i ∧
      u.getReg .x5 = s.getReg .x5 ∧ u.getReg .x6 = slot i ∧
      u.getReg .x10 = s.getMem (p + 16) ∧ RegsPreserved touched s u ∧
      u.getMem (slot i) = s.getMem p ∧ u.getMem (slot i + 8) = s.getMem (p + 8) ∧
      u.getMem (slot i + 16) = s.getMem (p + 16) ∧
      ∀ a, a ≠ slot i → a ≠ slot i + 8 → a ≠ slot i + 16 → u.getMem a = s.getMem a := by
  let u := transfer.res.toState s
  have mem (a : Word) : u.getMem a =
      if a = s.getReg .x6 + 16 then s.getMem (s.getReg .x7 + 16) else
      if a = s.getReg .x6 + 8 then s.getMem (s.getReg .x7 + 8) else
      if a = s.getReg .x6 + 0 then s.getMem (s.getReg .x7) else s.getMem a := rfl
  simp only [dest, fromReg, add_zero] at mem
  refine ⟨u, symRun_sound transfer move_at s pc (transfer_ok hi src dest fromReg),
    ?_, rfl, idx, rfl, dest, ?_, SymState.regsPreserved (st := transfer.res.st) (by decide) s _,
    ?_, ?_, ?_, ?_⟩
  · change (if !(s.getReg .x4).ult 412 then 0x1070#64 else 0x1054#64) = _
    have cmp : (s.getReg .x4).ult 412 = decide (i < 412) := by
      rw [idx, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [cmp]
    by_cases h : i < 412 <;> simp [h]
  · change s.getMem (s.getReg .x7 + 16) = _
    rw [fromReg]
  · rw [mem, if_neg (by simp), if_neg (by simp), if_pos rfl]
  · rw [mem, if_neg (by simp), if_pos rfl]
  · rw [mem, if_pos rfl]
  · intro a n0 n8 n16
    rw [mem, if_neg n16, if_neg n8, if_neg n0]

structure Linked (t : MachineState) (i : Nat) (word : Word) : Prop where
  left : ptr (t.getMem (slot i + 16)) 0 = slot (2*i)
  right : ptr (t.getMem (slot i + 16)) 1 = slot (2*i+1)
  queuedLeft : ptr (t.getMem (slot (2*i))) 0 = ptr word 0
  queuedRight : ptr (t.getMem (slot (2*i+1))) 0 = ptr word 1

private theorem links_run (pc : s.pc = 0x1054) (lo : 2 ≤ i) (hi : i < 412)
    (dest : s.getReg .x6 = slot i) (offset : s.getReg .x5 = BitVec.ofNat 64 (32*i)) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = 0x1070 ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x4 = s.getReg .x4 ∧
      RegsPreserved touched s t ∧ Linked t i (s.getReg .x10) ∧
      ∀ a, a ≠ slot i + 16 → a ≠ slot (2*i) → a ≠ slot (2*i+1) → t.getMem a = s.getMem a := by
  let t := links.res.toState s
  have mem (a : Word) : t.getMem a =
      if a = s.getReg .x6 + 16 then
        replaceWord32 (replaceWord32 (s.getMem (s.getReg .x6 + 16)) 0
          (extractWord32 (s.getReg .x6 + s.getReg .x5) 0)) 1
          (extractWord32 (s.getReg .x6 + s.getReg .x5 + 32) 0)
      else if a = s.getReg .x6 + s.getReg .x5 + 32 then
        replaceWord32 (s.getMem (s.getReg .x6 + s.getReg .x5 + 32)) 0
          (extractWord32 (s.getReg .x10) 1)
      else if a = s.getReg .x6 + s.getReg .x5 + 0 then
        replaceWord32 (s.getMem (s.getReg .x6 + s.getReg .x5)) 0
          (extractWord32 (s.getReg .x10) 0)
      else s.getMem a := rfl
  simp only [dest, offset, slot_child, slot_next, add_zero] at mem
  have hl := slot_nat (show 2*i < 824 by omega)
  have hr := slot_nat (show 2*i+1 < 824 by omega)
  have hd : (slot i + 16).toNat = 327680 + 32*i + 16 := by
    simp [BitVec.toNat_add, slot_nat (show i < 824 by omega)]
    omega
  refine ⟨_, symRun_sound links link_at s pc (links_ok lo hi dest offset), rfl, rfl, rfl,
    SymState.regsPreserved (st := links.res.st) (by decide) s _, ⟨?_,?_,?_,?_⟩, ?_⟩
  · change ptr (t.getMem _) 0 = _
    rw [mem, if_pos rfl, ptr, (extractWord32_replaceWord32_other _ _).2,
      (extractWord32_replaceWord32_same _ _).1]
    exact ptr_addr (by omega)
  · change ptr (t.getMem _) 1 = _
    rw [mem, if_pos rfl, ptr, (extractWord32_replaceWord32_same _ _).2]
    exact ptr_addr (by omega)
  · change ptr (t.getMem _) 0 = _
    rw [mem, if_neg (ne_of_apply_ne BitVec.toNat (by omega)),
      if_neg (ne_of_apply_ne BitVec.toNat (by omega)), if_pos rfl, ptr_splice]
  · change ptr (t.getMem _) 0 = _
    rw [mem, if_neg (ne_of_apply_ne BitVec.toNat (by omega)), if_pos rfl, ptr_splice]
  · intro a n16 nl nr
    rw [mem, if_neg n16, if_neg nr, if_neg nl]

private theorem advance_run (pc : s.pc = 0x1070) (idx : s.getReg .x4 = BitVec.ofNat 64 i)
    (hi : i < 824) :
    ∃ u, Steps image s 3 3 u ∧ u.pc = (if i+1 < 824 then 0x1028 else 0x107c) ∧
      u.getReg .x3 = s.getReg .x3 ∧ u.getReg .x4 = BitVec.ofNat 64 (i+1) ∧
      RegsPreserved touched s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have inc : s.getReg .x4 + 1 = BitVec.ofNat 64 (i+1) := by
    rw [idx, BitVec.ofNat_add]
    rfl
  refine ⟨_, symRun_sound advance next_at s pc (by trivial), ?_, rfl, inc,
    SymState.regsPreserved (st := advance.res.st) (by decide) s _, fun _ => rfl⟩
  change (if (s.getReg .x4 + 1).ult 824 then 0x1028#64 else 0x107c#64) = _
  rw [inc, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp

/-- A visit to an internal node takes seven extra instructions. -/
def cost (i : Nat) := 14 + (if i < 412 then 7 else 0)

structure Visit (s t : MachineState) (i : Nat) (p : Word) : Prop where
  pc : t.pc = if i+1 < 824 then 0x1028 else 0x107c
  base : t.getReg .x3 = 0x50000
  index : t.getReg .x4 = BitVec.ofNat 64 (i+1)
  regs : RegsPreserved touched s t
  low : t.getMem (slot i) = s.getMem p
  high : t.getMem (slot i + 8) = s.getMem (p + 8)
  node : i < 412 → Linked t i (s.getMem (p + 16))
  leaf : 412 ≤ i → t.getMem (slot i + 16) = s.getMem (p + 16)
  frame : ∀ a, a ≠ slot i → a ≠ slot i + 8 → a ≠ slot i + 16 →
    (i < 412 → a ≠ slot (2*i) ∧ a ≠ slot (2*i+1)) → t.getMem a = s.getMem a

theorem visit (pc : s.pc = 0x1028) (base : s.getReg .x3 = 0x50000)
    (index : s.getReg .x4 = BitVec.ofNat 64 i) (lo : 2 ≤ i) (hi : i < 824)
    (pending : ptr (s.getMem (slot i)) 0 = p) (src : Source p) :
    ∃ t, Steps image s (cost i) (cost i) t ∧ Visit s t i p := by
  obtain ⟨u, su, pu, bu, iu, off, dest, fromReg, ru, mu⟩ :=
    pointers_run pc base index hi pending
  obtain ⟨v, uv, pv, bv, iv, off', dest', data, rv, low, high, third, mv⟩ :=
    transfer_run pu iu hi src dest fromReg
  rw [bu] at bv
  rw [off] at off'
  rw [mu] at low high third data
  by_cases h : i < 412
  · rw [if_pos h] at pv
    obtain ⟨w, vw, pw, bw, iw, rw', child, mw⟩ := links_run pv lo h dest' off'
    rw [data] at child
    obtain ⟨t, wt, pt, bt, it, rt, mt⟩ := advance_run pw (iw.trans iv) hi
    have hl := slot_nat (show 2*i < 824 by omega)
    have hr := slot_nat (show 2*i+1 < 824 by omega)
    have hd := slot_nat hi
    have hd8 : (slot i + 8).toNat = 327680 + 32*i + 8 := by
      simp [BitVec.toNat_add, hd]
      omega
    rw [cost, if_pos h]
    refine ⟨_, ((su.trans uv).trans vw).trans wt, pt, bt.trans (bw.trans bv), it, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun r hr => (rt r hr).trans ((rw' r hr).trans ((rv r hr).trans (ru r hr)))
    · rw [mt, mw _ (by simp) (ne_of_apply_ne BitVec.toNat (by omega))
        (ne_of_apply_ne BitVec.toNat (by omega)), low]
    · rw [mt, mw _ (by simp) (ne_of_apply_ne BitVec.toNat (by omega))
        (ne_of_apply_ne BitVec.toNat (by omega)), high]
    · intro _
      constructor <;> rw [mt]
      · exact child.left
      · exact child.right
      · exact child.queuedLeft
      · exact child.queuedRight
    · omega
    · intro a n0 n8 n16 nc
      rw [mt, mw _ n16 (nc h).1 (nc h).2, mv _ n0 n8 n16, mu]
  · rw [if_neg h] at pv
    obtain ⟨t, vt, pt, bt, it, rt, mt⟩ := advance_run pv iv hi
    rw [cost, if_neg h]
    refine ⟨_, (su.trans uv).trans vt, pt, bt.trans bv, it, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun r hr => (rt r hr).trans ((rv r hr).trans (ru r hr))
    · rw [mt, low]
    · rw [mt, high]
    · exact fun h' => absurd h' h
    · intro _
      rw [mt, third]
    · intro a n0 n8 n16 _
      rw [mt, mv _ n0 n8 n16, mu]

end Alias29.U2752.Signer.SaveTop
