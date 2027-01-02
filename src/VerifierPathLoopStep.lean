import VerifierPathDivide
import VerifierDescriptors2752
import VerifierExtractStore
namespace Alias29.U2752.Verifier.PathLoop
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstDivide
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 25000

def radix (k : Fin 4) (i : Nat) := (pathRow k.val).getD (4*i) 0
def offset (i : Nat) := 16648 + 104*i
def stride (k : Fin 4) (i : Nat) := Wire.highStart (Wire.layout k) (144+i)
def high (k : Fin 4) (sig : Bytes 2752) (i : Nat) :=
  sig.toNat / 256^2549 / stride k i

def decoded (k : Fin 4) (sig : Bytes 2752) (i : Nat) :=
  Extract.decoded sig (radix k i) (offset i) 104 (stride k i)

theorem position : ∀ k : Fin 4, ∀ i : Fin 36,
    (pathRow k.val).getD (4*i.val+1) 0 = offset i.val := by decide +kernel

theorem decoded_pack (k : Fin 4) (sig : Wire.Sig2752 k) (i : Fin 36) :
    decoded k (Wire.pack sig) i.val = (Wire.fields sig).getD (144+i.val) 0 := by
  have h := Wire.image_read_path k sig i
  rw [position, show (pathRow k.val).getD (4*i.val+2) 0 = 104 from Combine.path_width k i] at h
  exact h

theorem stride_step (k : Fin 4) (i : Fin 36) :
    stride k (i.val+1) = stride k i.val * radix k i.val := by
  have bound : 144+i.val < (Wire.layout k).length := by rw [Wire.layout_length]; omega
  unfold stride Wire.highStart radix
  rw [← Nat.add_assoc, List.take_succ_eq_append_getElem bound, List.map_append,
    List.prod_append, (Wire.desc_path k i).1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bound]
  simp

theorem high_step (k : Fin 4) (sig : Bytes 2752) (i : Fin 36) :
    high k sig i.val / radix k i.val = high k sig (i.val+1) := by
  rw [high, high, stride_step, Nat.div_div_eq_div_mul]

theorem high_end (k : Fin 4) (sig : Bytes 2752) :
    high k sig 36 = sig.toNat / (256^2549 * highProduct k) := by
  have prod : stride k 36 = highProduct k := by
    unfold stride Wire.highStart
    rw [List.take_of_length_le (by rw [Wire.layout_length])]
    exact (Wire.layout_radices k).2
  rw [high, prod, Nat.div_div_eq_div_mul]

theorem canonical (k : Fin 4) (sig : Bytes 2752) :
    high k sig 36 = 0 ↔ Wire.unpack k sig ≠ none := by
  have positive : 0 < highProduct k := lt_trans (by decide : 0 < 256^202) (capacity.2 k).1
  rw [high_end, Nat.div_eq_zero_iff_lt (Nat.mul_pos (by decide) positive), ne_eq,
    Wire.unpack_eq_none_iff, not_le]

/-- The final test sees a quotient of zero on every packed input. -/
theorem high_pack (k : Fin 4) (sig : Wire.Sig2752 k) : high k (Wire.pack sig) 36 = 0 := by
  rw [canonical, Wire.unpack_pack]
  exact Option.some_ne_none _

/-- The index counts the 32-bit limbs below the top active one.
Each iteration drops at most one limb even if the quotient is zero. -/
def index (k : Fin 4) (sig : Bytes 2752) (m : Nat) : Nat → Nat
  | 0 => m
  | i+1 => nextIndex (index k sig m i) (high k sig (i+1))

def tail (i : Nat) := Extract.tailCost (offset i) 104

def bill (fee : Nat → Nat → Nat) (k : Fin 4) (sig : Bytes 2752) (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => bill fee k sig m i + (fee (index k sig m i) (high k sig (i+1)) + tail i)

abbrev steps := bill instructions
abbrev cost := bill cycles

theorem index_le (k : Fin 4) (sig : Bytes 2752) (m i : Nat) : index k sig m i ≤ m := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [index, nextIndex, lastIndex]
    split <;> omega

theorem cost_le (k : Fin 4) (sig : Bytes 2752) (m i : Nat) :
    cost k sig m i ≤ i * (8 + 15*(m+1)) + ((List.range i).map tail).sum := by
  induction i with
  | zero => simp [cost, bill]
  | succ i ih =>
    have fee : cycles (index k sig m i) (high k sig (i+1)) ≤ 8 + 15*(m+1) := by
      have bound := index_le k sig m i
      unfold cycles trimCost
      split_ifs <;> omega
    rw [cost, bill, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Nat.succ_mul]
    unfold cost at ih
    omega

theorem total (k : Fin 4) (sig : Bytes 2752) (m : Nat) (hm : m ≤ 50) :
    cost k sig m 36 ≤ 29084 := by
  have t := cost_le k sig m 36
  rw [show ((List.range 36).map tail).sum = 1256 by decide +kernel] at t
  omega
end
section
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
end
end Alias29.U2752.Verifier.PathLoop
