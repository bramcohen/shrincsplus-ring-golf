import SignRevealTopCode

/-! Read the selected HT3 marks and copy all 22 records. -/

namespace Alias29.U2752.Signer.Scan.Reveal.Top
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 3200

variable {entry s t : MachineState} {i leaf : Nat}

/-- State after the LWU. Its address can be four bytes into the
containing doubleword, so the load uses the interpreter's getWord32. -/
private structure Prepared (entry s : MachineState) (leaf i : Nat) : Prop where
  pc : s.pc = 0x1dc4
  base : s.getReg .x2 = 0x18d0
  dig : s.getReg .x3 = atN (0x42000 + 8*i)
  out : s.getReg .x4 = atN (0x70a80 + 24*i)
  lo : s.getReg .x5 = low (offset leaf i)
  left : s.getReg .x6 = atN (22 - i)
  ptr : (s.getReg .x8 <<< (4 : Nat)) + s.getReg .x5 = low (mark leaf i entry)
  word : s.getReg .x9 = (value leaf i entry).third
  hi : s.getReg .x11 = high (offset leaf i)
  inc : s.getReg .x12 = atN (width i)

private def maxDigit (s : MachineState) : Word :=
  42 - (if (s.getReg .x6 + 18446744073709551594).ult 1 then 1 else 0)

/-- Keep the index calculation separate from the LWU. In particular x9 is
the address in the upper bank, while x8 still holds the within-chain index. -/
private theorem findIndex (pc : s.pc = 0x1d9c) (ok : accessValid (s.getReg .x3) 8 = true) :
    ∃ u, Steps image s 9 9 u ∧ u.pc = 0x1dc0 ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x3 = s.getReg .x3 ∧
      u.getReg .x4 = s.getReg .x4 ∧ u.getReg .x5 = s.getReg .x5 ∧
      u.getReg .x6 = s.getReg .x6 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x8 = maxDigit s - s.getMem (s.getReg .x3) ∧
      u.getReg .x9 = (u.getReg .x8 <<< (2 : Nat)) + s.getReg .x11 ∧
      u.getReg .x12 = maxDigit s + 1 ∧ ∀ p, u.getMem p = s.getMem p := by
  have code : CodeAt image 0x1d9c indexCode := CodeAt.sub code_at 13 9 (by decide)
  refine ⟨_, symRun_sound index code s pc ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    fun _ => rfl⟩
  · change accessValid (s.getReg .x3 + 0) 8 = true
    rw [show s.getReg .x3 + 0 = s.getReg .x3 from BitVec.add_zero _]
    exact ok
  all_goals simp only [Result.toState_getReg, index.res, RegFile.get, E.eval, BinOp.eval]; rfl

private theorem loaded (s : MachineState) :
    (read32 s).getReg .x9 = (s.getWord32 (s.getReg .x9)).zeroExtend 64 := rfl

private theorem width_pos (i : Nat) : 1 ≤ width i := by unfold width; split <;> decide

private theorem prepare (hl : leaf < 412) (hi : i < 22) (cur : Cursor leaf i s)
    (mem : Frame entry s 0x70a80 (0x70a80 + 24*i))
    (bound : (digit entry i).toNat < width i) :
    ∃ t, Steps image s 10 10 t ∧ Prepared entry t leaf i ∧ ∀ p, t.getMem p = s.getMem p := by
  have valid : accessValid (s.getReg .x3) 8 = true := by
    rw [cur.dig]
    exact valid8 (by omega) (by omega)
  obtain ⟨u, run, pc, base, dig, out, lo, left, highPtr, read, addr, inc, same⟩ :=
    findIndex (cur.pc.trans (if_pos hi)) valid
  have md := data hi hl mem
  have w : width i ≤ 43 := by unfold width; split <;> decide
  have x : u.getReg .x8 = atN (width i - 1 - (digit entry i).toNat) := by
    rw [read, maxDigit, cur.left, clipped hi, cur.dig, md.1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le, atN_nat (by omega), atN_nat (by omega)]
    rw [BitVec.le_def, atN_nat (by omega)]
    omega
  have ptr : u.getReg .x9 = high (mark leaf i entry) := by
    rw [addr, x, cur.hi, high_add]
    rfl
  have good : accessValid (u.getReg .x9) 4 = true := by
    have hk := (mark_bounds (s := entry) hl hi).2.2
    rw [ptr, high]
    apply accessValid_of_nat
    · rw [atN_nat (by omega), MEMORY_BYTES]
      omega
    · rw [atN_nat (by omega)]
      omega
  refine ⟨_, run.trans (load pc good), ⟨?_, base.trans cur.base, dig.trans cur.dig,
    out.trans cur.out, lo.trans cur.lo, left.trans cur.left, ?_, ?_, highPtr.trans cur.hi, ?_⟩, same⟩
  · change u.pc + 4 = _
    rw [pc]
    rfl
  · change (u.getReg .x8 <<< (4 : Nat)) + u.getReg .x5 = _
    rw [x, lo, cur.lo, low_add]
    rfl
  · rw [loaded, ptr]
    unfold MachineState.getWord32
    rw [same]
    exact md.2.2.2
  · change u.getReg .x12 = _
    rw [inc, maxDigit, cur.left, clipped hi, show (1 : Word) = atN 1 from rfl, plus]
    rw [Nat.sub_add_cancel (width_pos i)]

private theorem topCopy {p : Nat} {v : Record} (bound : p+24 ≤ 0x72000)
    (mem : ∀ a, t.getMem a =
      if a = atN p + 8 then v.second else if a = atN p then v.first
      else if a = atN p + 16 then v.third else s.getMem a) :
    Frame s t p (p+24) ∧ Written t p v := by
  obtain ⟨h8,h16,h816⟩ := distinct (atN p)
  apply copied bound
  · intro a h h' h''
    rw [mem, if_neg h', if_neg h, if_neg h'']
  · simp only [mem, if_neg h8, if_neg (Ne.symm h16), if_neg (Ne.symm h816),
      ↓reduceIte, and_self]

private theorem finish (hl : leaf < 412) (hi : i < 22) (prep : Prepared entry s leaf i)
    (mem : Frame entry s 0x70a80 (0x70a80 + 24*i)) :
    ∃ t, Steps image s 15 15 t ∧ Cursor leaf (i+1) t ∧
      Frame s t (0x70a80+24*i) (0x70a80+24*i+24) ∧
      Written t (0x70a80+24*i) (value leaf i entry) := by
  have code : CodeAt image 0x1dc4 copyCode := CodeAt.sub code_at 23 15 (by decide)
  have ok : Checks (s.getReg .x4) ((s.getReg .x8 <<< (4 : Nat)) + s.getReg .x5) := by
    rw [prep.out, prep.ptr]
    exact checks hi (mark_bounds (s := entry) hl hi).2.2
  have md := data hi hl mem
  have regs : Cursor leaf (i+1) (copy.res.toState s) := by
    refine ⟨?_, prep.base, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Result.toState_pc, copy.res, E.eval, CmpOp.eval, BinOp.eval]
      exact (congrArg (fun x : Word => if x + 18446744073709551615 != 0 then (0x1d9c : Word)
        else 0x1e00) prep.left).trans (branch _ _ hi (le_refl 22))
    · change s.getReg .x3 + atN 8 = _
      rw [prep.dig, plus, Nat.mul_succ, Nat.add_assoc]
    · change s.getReg .x4 + atN 24 = _
      rw [prep.out, plus, Nat.mul_succ, Nat.add_assoc]
    · change s.getReg .x5 + (s.getReg .x12 <<< (4 : Nat)) = _
      rw [prep.lo, prep.inc, BitVec.add_comm, low_add, stride]
    · change s.getReg .x6 + 18446744073709551615 = _
      rw [prep.left, counter hi (le_refl 22)]
    · change s.getReg .x11 + (s.getReg .x12 <<< (2 : Nat)) = _
      rw [prep.hi, prep.inc, BitVec.add_comm, high_add, stride]
  refine ⟨_, symRun_sound copy code s prep.pc ?_, regs, ?_⟩
  · simp only [Result.obligs, copy.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero]
    exact ok
  · apply topCopy (by omega)
    intro a
    simp only [Result.toState_getMem, copy.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero]
    change (if a = s.getReg .x4 + 8 then s.getMem ((s.getReg .x8 <<< (4 : Nat)) + s.getReg .x5 + 8)
      else if a = s.getReg .x4 then s.getMem ((s.getReg .x8 <<< (4 : Nat)) + s.getReg .x5)
      else if a = s.getReg .x4 + 16 then s.getReg .x9 else s.getMem a) = _
    rw [prep.out, prep.ptr, prep.word, md.2.1, md.2.2.1]

private theorem step (hl : leaf < 412) (hi : i < 22) (cur : Cursor leaf i s)
    (mem : Frame entry s 0x70a80 (0x70a80 + 24*i))
    (bound : (digit entry i).toNat < width i) :
    ∃ t, Steps image s 25 25 t ∧ Cursor leaf (i+1) t ∧
      Frame s t (0x70a80+24*i) (0x70a80+24*i+24) ∧
      Written t (0x70a80+24*i) (value leaf i entry) := by
  obtain ⟨u, r, prep, same⟩ := prepare hl hi cur mem bound
  obtain ⟨t, q, next, frame, out⟩ :=
    finish hl hi prep (fun p hp => (same _).trans (mem p hp))
  exact ⟨t, r.trans q, next, fun p hp => (frame p hp).trans (same p), out⟩

theorem run (pc : entry.pc = 0x1d68) (base : entry.getReg .x2 = 0x18d0)
    (hl : (entry.getMem 0x1100).toNat < 412)
    (digits : ∀ i, i < 22 → (digit entry i).toNat < width i) :
    ∃ t, Steps image entry 563 566 t ∧ t.pc = 0x1e00 ∧ t.getReg .x2 = 0x18d0 ∧
      Frame entry t 0x70a80 0x70c90 ∧
      ∀ i, i < 22 → Written t (0x70a80+24*i) (value (entry.getMem 0x1100).toNat i entry) := by
  let leaf := (entry.getMem 0x1100).toNat
  obtain ⟨s, r, cur, mem⟩ := setupRun (leaf := leaf) pc base rfl
  obtain ⟨t,q,last,frame,out⟩ :=
    walk (cur := Cursor leaf) (value := fun i => value leaf i entry)
      (lo := 0x70a80) (n := 22) (k := 25) (c := 25) (entry := entry)
      (by decide) (fun i _ h a b => step hl h a b (digits i h))
      22 (Nat.zero_add _) cur (fun a _ => mem a)
  refine ⟨_, r.trans q, last.pc.trans (if_neg (by decide)), last.base, ?_,
    fun i h => out i (Nat.zero_le _) h⟩
  intro p hp
  exact (frame _ hp).trans (mem _)

end Alias29.U2752.Signer.Scan.Reveal.Top
