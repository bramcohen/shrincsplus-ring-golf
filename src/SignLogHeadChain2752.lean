import Alias29Reloc
import Alias29StartBase
import WordMem

/-! See docs/reduction/SignLogHeadAppend2752.md. -/
namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {im : Image} {s t u : MachineState} {p q endSlot : Word} {xs : List Word} {r : Nat}

def words : List (BitVec 32) :=
  [0x02080463,0x00083983,0x00d99663,0x00883983,0x02f98063,
   0xfff88893,0x00088c63,0x01c80913,0x01c86803,0xfddff06f,
   0x00892023,0x02c08067,0x27008067]

abbrev Site (im : Image) := CodeAt im 0x3c78 words

def pointer (s : MachineState) (a : Word) : Word := (s.getWord32 a).zeroExtend 64

def clobber : List Reg := [.x16,.x17,.x18,.x19]

structure Same (s t : MachineState) : Prop where
  regs : RegsPreserved clobber s t
  mem : t.mem = s.mem

theorem Same.trans (a : Same s t) (b : Same t u) : Same s u :=
  ⟨fun x hx => (b.regs x hx).trans (a.regs x hx),b.mem.trans a.mem⟩

structure Node (p : Word) : Prop where
  nonzero : p ≠ 0
  low : accessValid p 8 = true
  high : accessValid (p+8) 8 = true
  link : accessValid (p+28) 4 = true

inductive Chain (s : MachineState) : Word → List Word → Word → Prop where
  | nil {a : Word} (valid : accessValid a 4 = true) (zero : pointer s a = 0) :
      Chain s a [] a
  | cons {a p d : Word} {xs : List Word} (valid : accessValid a 4 = true)
      (read : pointer s a = p) (node : Node p) (tail : Chain s (p+28) xs d) :
      Chain s a (p::xs) d

theorem Chain.keep (a : Chain s p xs endSlot) (mem : t.mem = s.mem) :
    Chain t p xs endSlot := by
  induction a with
  | nil valid zero =>
    exact .nil valid (by simp only [pointer,WordMem.getWord32_eq,MachineState.getMem,mem]; exact zero)
  | cons valid read node _ ih =>
    exact .cons valid (by simp only [pointer,WordMem.getWord32_eq,MachineState.getMem,mem]; exact read) node ih

def Different (s : MachineState) (p : Word) :=
  s.getMem p ≠ s.getReg .x13 ∨ s.getMem (p+8) ≠ s.getReg .x15

def Accept (s : MachineState) (xs : List Word) (r : Nat) :=
  xs.length < r ∧ ∀ a ∈ xs, Different s a

theorem Same.accept (a : Same s t) : Accept t xs r ↔ Accept s xs r := by
  unfold Accept Different MachineState.getMem
  rw [a.mem,a.regs .x13 (by unfold clobber; decide),a.regs .x15 (by unfold clobber; decide)]

def Cursor (s : MachineState) (p : Word) (r : Nat) :=
  s.pc = 0x3c78 ∧ s.getReg .x18 = p ∧ s.getReg .x16 = pointer s p ∧
    s.getReg .x17 = BitVec.ofNat 64 r

theorem one {m : Micro} {w : BitVec 32} (op : fetch im s = decodeInstruction w)
    (eq : (decodeInstruction w).bind classify = some m)
    (cost : (decodeInstruction w).map instructionCycles = some 1)
    (step : m.exec s = some t) : Steps im s 1 1 t := by
  cases h : decodeInstruction w with
  | none => simp [h] at eq
  | some i =>
    rw [h] at op eq cost
    have e : instructionCycles i = 1 := Option.some.inj cost
    exact (Steps.step op ((classify_sound (m := m) (show classify i = some m from eq) s).trans step)
      (.refl _)).of_eq rfl (by omega)

end Alias29.U2752.LogHeads.Append
