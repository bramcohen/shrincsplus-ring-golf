import VerifierPathLoopDigits

/-! A divide, extraction and store in the path loop at PC 6224.
The cursor advances even if the remaining high quotient is zero. -/
namespace Alias29.U2752.Verifier.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstDivide Descriptors
open Combine (slot)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000

variable {s t u : MachineState} {k : Fin 4} {sig : Bytes 2752} {i m : Nat}

structure Cursor (s : MachineState) (k : Fin 4) (sig : Bytes 2752) (i m : Nat) : Prop where
  pc : s.pc = if i < 36 then 6224 else 6480
  desc : s.getReg .x12 = slot (pathBase k) i
  out : s.getReg .x13 = slot 0x5000 i
  lim : s.getReg .x14 = slot 0x5000 36
  active : Active s m (high k sig i)
  tables : Tables s
  buf : readBuffer s 80 2752 = sig

/-- Only the written records in [i,j) and the high limbs can change. -/
def Frame (s t : MachineState) (i j : Nat) : Prop :=
  ∀ p : Word, (p.toNat < 0x6000 ∨ 0x60cc ≤ p.toNat) →
    (p.toNat < 0x5000 + 32*i ∨ 0x5000 + 32*j ≤ p.toNat) → t.getMem p = s.getMem p

theorem frame_buffer (h : ∀ p : Word, p.toNat < 2832 → t.getMem p = s.getMem p) :
    readBuffer t 80 2752 = readBuffer s 80 2752 := by
  apply (Pack.read_iff t 80 344 _ (by decide) (by decide)).mpr
  intro a ha
  rw [h _ (by rw [Pack.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  exact (Pack.read_iff s 80 344 _ (by decide) (by decide)).mp rfl a ha

theorem slot_nat (hi : i ≤ 36) : (slot 0x5000 i).toNat = 0x5000 + 32*i := by
  rw [slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem slot_inc (a i : Nat) : slot a i + 32 = slot a (i+1) := by
  rw [slot, slot, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add _ 32]
  rfl

structure Written (t : MachineState) (k : Fin 4) (sig : Bytes 2752) (i : Fin 36) : Prop where
  record : Combine.record t (slot 0x5000 i.val) = decoded k sig i.val
  modulus : t.getMem (slot 0x5000 i.val + 24) = BitVec.ofNat 64 (Wire.pathMod k i)

variable {a : Fin 36}

theorem Cursor.divide (p : Cursor s k sig a.val m) :
    ∃ u, Steps image s (instructions m (high k sig (a.val+1))) (cycles m (high k sig (a.val+1))) u ∧
      Divided s u m (radix k a.val) (high k sig a.val) 6292 := by
  obtain ⟨atPtr, d, pos, bound⟩ := p.tables.at_path k a p.desc
  rw [← high_step]
  exact PathDivide.run (p.pc.trans (if_pos a.isLt)) p.active pos bound atPtr.loads.1 d.radix

theorem Cursor.ready (p : Cursor s k sig a.val m)
    (d : Divided s u m (radix k a.val) (high k sig a.val) 6292) :
    Extract.Ready u sig (radix k a.val) (offset a.val) 104 (stride k a.val) ∧
      u.getMem (u.getReg .x12 + 24) = BitVec.ofNat 64 (Wire.pathMod k a) := by
  have table := p.tables.after_divide d.frame
  obtain ⟨addr, field, _, bound⟩ := table.at_path k a ((d.regs _ (by decide)).trans p.desc)
  refine ⟨⟨⟨addr.loads.2.1, addr.loads.2.2.1, addr.loads.2.2.2⟩, ?_, ?_, ?_, ?_⟩, field.modulus⟩
  · exact (frame_buffer (fun p hi => d.frame p (.inl (by omega)))).trans p.buf
  · change (u.getMem (u.getReg .x12 + 8)).toNat = _
    rw [field.start, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [field.width]; rfl
  · rw [d.digit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      ((Nat.mod_lt _ (show 0 < radix k a.val from (path_bounds k a).1.1)).trans_le
        (le_trans bound (by decide : 2^28 ≤ 2^64)))]
    rfl

/-- One complete descriptor. The tail cost includes the unsigned loop
branch, which reaches PC 6480 only on the last iteration. -/
theorem Cursor.step (p : Cursor s k sig a.val m) :
    let q := high k sig (a.val+1)
    ∃ t, Steps image s (instructions m q + tail a.val) (cycles m q + tail a.val) t ∧
      Cursor t k sig (a.val+1) (nextIndex m q) ∧ Written t k sig a ∧
      (t.getReg .x26 = 0 ↔ q = 0) ∧ Frame s t a.val (a.val+1) := by
  obtain ⟨u, divide, d⟩ := p.divide
  obtain ⟨ready, modulus⟩ := p.ready d
  have out := (d.regs .x13 (by decide)).trans p.out
  have lim := (d.regs .x14 (by decide)).trans p.lim
  have loc : (u.getReg .x13).toNat = 0x5000 + 32*a.val :=
    (congrArg BitVec.toNat out).trans (slot_nat (by omega))
  obtain ⟨t, store, result, pc⟩ := Extract.path_step k a d.pc ready
    (by unfold offset; omega) out lim
  have frame : Frame s t a.val (a.val+1) := by
    intro w hw ho
    exact (result.frame w (by omega)).trans (d.frame w hw)
  have tables : Tables t := p.tables.keep fun w lo _ =>
    frame w (by unfold descriptors base at lo; omega) (by unfold descriptors base at lo; omega)
  have buf : readBuffer t 80 2752 = sig :=
    (frame_buffer (fun w hw => frame w (by omega) (by omega))).trans p.buf
  refine ⟨t, divide.trans store, ⟨pc, ?_, ?_, ?_, ?_, tables, buf⟩,
    ⟨?_, ?_⟩, ?_, frame⟩
  · rw [result.descriptor, d.regs _ (by decide), p.desc, slot_inc]
  · rw [result.output, out, slot_inc]
  · exact (result.regs _ (by decide)).trans lim
  · rw [← high_step]
    exact result.active (by omega) d.active
  · rw [← out]; exact result.record
  · rw [← out, result.modulus, modulus]
  · rw [result.regs _ (by decide), d.zero, high_step]

end Alias29.U2752.Verifier.PathLoop
