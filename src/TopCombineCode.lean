import KeygenImageChecks
import SignImage2752
import WordMem

/-! The 33 words of HT3 combine up to filter in
generators/ht3_image_2752.py. Indices count words from the HT3 entry.
Pointer list entries can lie in either half of a doubleword. -/

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def code : List (BitVec 32) :=
  [0x00200393, 0x01026e03, 0x030e6e83, 0x034e6f03, 0x07eefa63,
   0x070e6f83, 0x074e6403, 0x068ff063, 0x000ee883, 0x000fe903,
   0x004f8f93, 0x0188e403, 0x01896483, 0xfe9412e3, 0x08620863,
   0x00026403, 0x02c26483, 0xe89472e3, 0x01046683, 0x01169663,
   0x01446683, 0x01268663, 0x02040413, 0xfe9ff06f, 0x03426483,
   0x0084a023, 0x00448493, 0x02922a23, 0x03826403, 0xfa84e2e3,
   0x00c0006f, 0x004e8e93, 0xf91ff06f]

def off (i : Nat) := BitVec.ofNat 64 (4*i)
def loc (base : Word) (i : Nat) := base + off i
def Code (im : Image) (base : Word) := CodeAt im (loc base 318) code

theorem keygen : Code Keygen.Image2752.image 0x1148 :=
  CodeAt.sub Keygen.Image2752.tree_at 318 33 (by decide)

theorem signer : Code Signer.image 0x5808 :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- Decode the indexed instruction and check its unit cycle price. -/
def Decoded (i : Nat) (m : Micro) :=
  (if i < 318 then none else code[i-318]?).bind
    (fun w => (decodeInstruction w).map (fun op => (classify op, instructionCycles op))) =
      some (some m, 1)

variable {im : Image} {base : Word} {s t u : MachineState} {i : Nat}

private theorem checked (c : Code im base) {m : Micro} (dec : Decoded i m)
    (pc : s.pc = loc base i) (run : m.exec s = some t) : Steps im s 1 1 t := by
  unfold Decoded at dec
  split at dec
  · contradiction
  rename_i h
  cases hw : code[i-318]? with
  | none => rw [hw] at dec; contradiction
  | some w =>
    rw [hw, Option.bind_some] at dec
    cases op : decodeInstruction w with
    | none => rw [op] at dec; contradiction
    | some ins =>
      rw [op, Option.map_some, Option.some.injEq, Prod.mk.injEq] at dec
      have here : s.pc = loc base 318 + BitVec.ofNat 64 (4*(i-318)) := by
        rw [pc, loc, loc, off, off, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 4*318 + 4*(i-318) = 4*i by omega]
      have fetch := (CodeAt.fetch_at c _ w hw s here).trans op
      have step := (classify_sound dec.1 s).trans run
      exact (Steps.step fetch step (Steps.refl _)).of_eq rfl (by rw [dec.2])

private theorem next (base : Word) (i : Nat) : loc base i + 4 = loc base (i+1) := by
  rw [loc, loc, off, off, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem Code.add (c : Code im base) (i : Nat) (rd rs : Reg) (k : Word)
    (dec : Decoded i (.alu rd .add (.reg rs) (.imm k))) (pc : s.pc = loc base i) :
    Steps im s 1 1 ((s.setReg rd (s.getReg rs + k)).setPC (loc base (i+1))) := by
  apply checked c dec pc
  rw [Micro.exec, pc, next]
  rfl

def read (s : MachineState) (p : Word) := (s.getWord32 p).zeroExtend 64
def span (p : Word) (n : Nat) := p.toNat % 4 = 0 ∧ p.toNat + n ≤ MEMORY_BYTES

theorem span.access {p : Word} {n : Nat} (h : span p n) (k : Word)
    (al : k.toNat % 4 = 0) (fit : k.toNat + 4 ≤ n) : accessValid (p+k) 4 = true := by
  obtain ⟨a, b⟩ := h
  unfold MEMORY_BYTES at b
  have addr : (p+k).toNat = p.toNat + k.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat <;> simp only [addr, MEMORY_BYTES] <;> omega

theorem Code.load (c : Code im base) (i : Nat) (rd rs : Reg) (k : Word)
    (dec : Decoded i (.load .wu rd rs k)) (pc : s.pc = loc base i)
    (valid : accessValid (s.getReg rs + k) 4 = true) :
    Steps im s 1 1 ((s.setReg rd (read s (s.getReg rs + k))).setPC (loc base (i+1))) := by
  apply checked c dec pc
  rw [Micro.exec, LoadKind.width, if_pos valid, pc, next]
  rfl

theorem Code.store (c : Code im base) (i : Nat) (rs rd : Reg) (k : Word)
    (dec : Decoded i (.store .w rs rd k)) (pc : s.pc = loc base i)
    (valid : accessValid (s.getReg rs + k) 4 = true) :
    Steps im s 1 1 ((s.setWord32 (s.getReg rs + k) ((s.getReg rd).truncate 32)).setPC
      (loc base (i+1))) := by
  apply checked c dec pc
  rw [Micro.exec, StoreKind.width, if_pos valid, pc, next]
  rfl

private theorem target (base : Word) (i j : Nat) :
    loc base i + (off j - off i) = loc base j := by
  rw [loc, loc, BitVec.add_assoc, BitVec.add_comm (off i), BitVec.sub_add_cancel]

theorem Code.jump (c : Code im base) (i j : Nat)
    (dec : Decoded i (.jal .x0 (off j - off i))) (pc : s.pc = loc base i) :
    Steps im s 1 1 (s.setPC (loc base j)) := by
  apply checked c dec pc
  rw [Micro.exec, pc, target]
  rfl

theorem Code.test (c : Code im base) (i j : Nat) (op : CmpOp) (r q : Reg)
    (dec : Decoded i (.branch op r q (off j - off i))) (pc : s.pc = loc base i) :
    Steps im s 1 1 (s.setPC (loc base
      (if op.eval (s.getReg r) (s.getReg q) then j else i+1))) := by
  apply checked c dec pc
  rw [Micro.exec, pc, target, next]
  split <;> rfl

def scratch : List Reg := [.x7,.x8,.x9,.x13,.x17,.x18,.x28,.x29,.x30,.x31]

structure Kept (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  mem : t.mem = s.mem

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨a.regs.trans b.regs (fun _ e => e) (fun _ e => e), b.mem.trans a.mem⟩

theorem Kept.read (a : Kept s t) (p : Word) : read t p = read s p := by
  rw [TopCombine.read, MachineState.getWord32, MachineState.getMem, a.mem]
  rfl

end Alias29.U2752.TopCombine
