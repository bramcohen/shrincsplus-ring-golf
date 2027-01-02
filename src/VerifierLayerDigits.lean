import VerifierLayerDecoder
import CoverageRun

/-! Read back the accepted digits, the nine coverage inputs and the
operands of the next REMU. This does not execute the sibling check. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open RankFront (output)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 620000

variable {s t : MachineState} {l : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

theorem Decoded.digits (d : Decoded s t l x v) : SplitDecoder.digits t l = v.word := by
  have observed := d.observed
  simp only [SplitDecoder.observe] at observed
  split at observed
  · exact congrArg Draw.Entry.word (Option.some.inj observed)
  · contradiction

theorem Decoded.valid (d : Decoded s t l x v) :
    (layer l.val).Valid (SplitDecoder.digits t l) ∧
    rank (layer l.val) (SplitDecoder.digits t l) = v.index := by
  rw [d.digits]
  obtain ⟨_,_,ok,back,_⟩ := Draw.readback l.isLt d.accepted
  exact ⟨ok,back⟩

theorem Decoded.word (d : Decoded s t l x v) (i : Fin ((layer l.val).plain + 9)) :
    t.getMem (BitVec.ofNat 64 (output + 8*i.val)) = BitVec.ofNat 64 (v.word i) := by
  rw [← d.digits]
  simp only [SplitDecoder.digits, Uniform2752.Rank.WordScan.unpack, SplitDecoder.readback,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Decoded.lastNine (d : Decoded s t l x v) (i : Fin 9) :
    t.getMem (BitVec.ofNat 64 (output + 8*(layer l.val).plain) + BitVec.ofNat 64 (8*i.val)) =
      VerifyCoverage.digit l.val v.word i := by
  rw [← BitVec.ofNat_add, Nat.add_assoc, ← Nat.mul_add]
  exact d.word (Fin.natAdd (layer l.val).plain i)

/-- The offsets used immediately after the split and when selecting
the coverage suffix are word four and word five of the same row. -/
theorem Decoded.control (d : Decoded s t l x v) :
    t.getMem (t.getReg .x4 + 32) = BitVec.ofNat 64 (newCT l.val) ∧
    t.getMem (t.getReg .x4 + 40) = BitVec.ofNat 64 (layer l.val).plain := by
  rw [d.ptr]
  exact ⟨d.data l 4,d.data l 5⟩

theorem Decoded.carry (d : Decoded s t l x v) :
    rv64_remu (t.getReg .x29) (t.getMem (t.getReg .x4 + 32)) = BitVec.ofNat 64 v.carry := by
  have eq : x.toNat / newNX l.val % newCT l.val = v.carry := by
    have ok := d.accepted
    rw [Draw.decode_eq l.isLt] at ok
    split at ok
    · exact congrArg Draw.Entry.carry (Option.some.inj ok)
    · contradiction
  obtain ⟨_,_,_,_,pos,small,_⟩ := Draw.widths l.val l.isLt
  have bound : newCT l.val < 2^64 := by omega
  have ct : (BitVec.ofNat 64 (newCT l.val)).toNat = newCT l.val :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt bound)
  have nz : BitVec.ofNat 64 (newCT l.val) ≠ 0#64 := by
    intro h
    rw [h] at ct
    exact (Nat.ne_of_gt pos) ct.symm
  rw [d.control.1, ← BitVec.toNat_inj, rv64_remu_toNat _ _ nz, ct, d.quotient, eq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Draw.readback l.isLt d.accepted).1.trans bound)]

end Alias29.U2752.Verifier.LayerDraw
