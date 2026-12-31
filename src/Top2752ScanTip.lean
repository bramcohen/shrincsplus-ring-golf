import Top2752ScanInsert
import Top2752ScanPackets
import HT3Matched2752

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle merkleNodeOf packHdr0)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

/-- Registers a list insertion may change. -/
def tipRegs : List Reg := TopSeek.scratch ++ TopHash.clobber ++ [.x26]

/-- Words a list insertion into frame `j` with cap `c` may change. -/
def Writes (j c : Nat) (p : Word) : Prop :=
  (0x2000 ≤ p.toNat ∧ p.toNat < 0x2060) ∨ p = addr j ∨
  ((lists j).toNat ≤ p.toNat ∧ p.toNat < (lists j).toNat + 32 * c)

structure Inserted (s t : MachineState) (j c : Nat) (lr : Nat → Ent → Nat × Nat)
    (es : List Ent) (e : Ent) : Prop where
  frame : t.getReg .x4 = addr j
  regs : RegsPreserved tipRegs s t
  node : Node t j (es ++ [e]) lr c
  twins : t.getReg .x26 = if e.v ∈ es.map Ent.v then 1 else s.getReg .x26
  tree : t.getMem 0x2008 = s.getMem 0x2008
  mem : ∀ p, ¬ Writes j c p → t.getMem p = s.getMem p

/-! ### Numbers of the installed heap -/

theorem frameAt_zero (j : Nat) : frameAt j 0 = addr j := by
  simp [frameAt]

theorem zext_half (m : MachineState) (p : Word) (k : Nat) :
    (extractWord32 (m.getMem p) k).zeroExtend 64 = BitVec.ofNat 64 (half m p k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, half]

theorem ofNat_toNat_word (x : Word) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem addr_lt {j : Nat} (hj : j < 824) : (addr j).toNat + 64 ≤ 0xc0000 := by
  rw [HT3.Frames.addr_nat (by omega)]; omega

theorem span_addr {j : Nat} (hj : j < 824) : TopHash.Span (addr j) 64 := by
  have := HT3.Frames.addr_nat (j := j) (by omega)
  exact ⟨by omega, by rw [show MEMORY_BYTES = 16777216 from rfl]; omega, by omega⟩


end Alias29.U2752.Top.Mem
