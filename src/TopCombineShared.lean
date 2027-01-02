import TopCombineCode

/-! Relative addresses for the two combine layouts. The variant with
a callback inserts fifteen words before reuse. All branches crossing
this gap are decoded again at their actual displacements. -/

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

/-- The HT3 case counts words from its entry. The callback case
counts from matched, so the backwards branch there has index zero. -/
def index (cb : Bool) (i : Nat) :=
  if cb then if i = 240 then 0 else if i < 332 then i-239 else i-224 else i

def addrAt (cb : Bool) (base : Word) (i : Nat) := loc base (index cb i)

/-- Falling through the label comparison enters the root guard,
whereas a jump to reuse skips it. -/
def rowIndex (cb : Bool) (i : Nat) := if cb then i-239 else i
def rowAt (cb : Bool) (base : Word) (i : Nat) := loc base (rowIndex cb i)

def combinedCode (cb : Bool) : List (BitVec 32) :=
  if cb then
    code.take 4 ++ [0x0beef863,0x070e6f83,0x074e6403,0x088ffe63] ++
    (code.drop 8).take 6 ++
    [0x02621e63,0x01836683,0x000e6403,0x00168493,0x0014d493,0x00549493,
     0x008484b3,0x0a98f863,0x040e6403,0x00068493,0x0014d493,0x00549493,
     0x008484b3,0x08997c63,0xfa9ff06f] ++
    (code.drop 14).take 3 ++ [0xe49472e3] ++ (code.drop 18).take 11 ++
    [0xf684e4e3,0x00c0006f,0x004e8e93,0xf55ff06f]
  else code

def Flow (im : Image) (base : Word) (cb : Bool) :=
  CodeAt im (addrAt cb base 318) (combinedCode cb)

variable {im : Image} {base : Word} {s t : MachineState} {i : Nat} {cb : Bool}

theorem Code.flow (c : Code im base) : Flow im base false := c

def Check (cb : Bool) (i : Nat) (m : Micro) :=
  (if index cb i < index cb 318 then none else (combinedCode cb)[index cb i-index cb 318]?).bind
    (fun w => (decodeInstruction w).map (fun op => (classify op, instructionCycles op))) =
      some (some m, 1)

private theorem checked (c : Flow im base cb) {m : Micro} (dec : Check cb i m)
    (pc : s.pc = addrAt cb base i) (run : m.exec s = some t) : Steps im s 1 1 t := by
  unfold Check at dec
  split at dec
  · contradiction
  rename_i h
  cases hw : (combinedCode cb)[index cb i-index cb 318]? with
  | none => rw [hw] at dec; contradiction
  | some w =>
    rw [hw, Option.bind_some] at dec
    cases op : decodeInstruction w with
    | none => rw [op] at dec; contradiction
    | some ins =>
      rw [op, Option.map_some, Option.some.injEq, Prod.mk.injEq] at dec
      have here : s.pc = addrAt cb base 318 +
          BitVec.ofNat 64 (4*(index cb i-index cb 318)) := by
        rw [pc,addrAt,addrAt,loc,loc,off,off,BitVec.add_assoc,← BitVec.ofNat_add,
          show 4*index cb 318 + 4*(index cb i-index cb 318) = 4*index cb i by omega]
      have fetch := (CodeAt.fetch_at c _ w hw s here).trans op
      have step := (classify_sound dec.1 s).trans run
      exact (Steps.step fetch step (Steps.refl _)).of_eq rfl (by rw [dec.2])

private theorem next (base : Word) (i : Nat) : loc base i + 4 = loc base (i+1) := by
  rw [loc, loc, off, off, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem Flow.add (c : Flow im base cb) (i : Nat) (rd rs : Reg) (k : Word)
    (dec : Check cb i (.alu rd .add (.reg rs) (.imm k)) ∧ index cb i+1 = index cb (i+1))
    (pc : s.pc = addrAt cb base i) :
    Steps im s 1 1 ((s.setReg rd (s.getReg rs + k)).setPC (addrAt cb base (i+1))) := by
  apply checked c dec.1 pc
  rw [Micro.exec,pc,addrAt,next,dec.2]
  rfl

theorem Flow.load (c : Flow im base cb) (i : Nat) (rd rs : Reg) (k : Word)
    (dec : Check cb i (.load .wu rd rs k) ∧ index cb i+1 = index cb (i+1))
    (pc : s.pc = addrAt cb base i) (valid : accessValid (s.getReg rs + k) 4 = true) :
    Steps im s 1 1 ((s.setReg rd (read s (s.getReg rs + k))).setPC (addrAt cb base (i+1))) := by
  apply checked c dec.1 pc
  rw [Micro.exec,LoadKind.width,if_pos valid,pc,addrAt,next,dec.2]
  rfl

theorem Flow.store (c : Flow im base cb) (i : Nat) (rs rd : Reg) (k : Word)
    (dec : Check cb i (.store .w rs rd k) ∧ index cb i+1 = index cb (i+1))
    (pc : s.pc = addrAt cb base i) (valid : accessValid (s.getReg rs + k) 4 = true) :
    Steps im s 1 1 ((s.setWord32 (s.getReg rs + k) ((s.getReg rd).truncate 32)).setPC
      (addrAt cb base (i+1))) := by
  apply checked c dec.1 pc
  rw [Micro.exec,StoreKind.width,if_pos valid,pc,addrAt,next,dec.2]
  rfl

private theorem target (base : Word) (i j : Nat) :
    loc base i + (off j - off i) = loc base j := by
  rw [loc, loc, BitVec.add_assoc, BitVec.add_comm (off i), BitVec.sub_add_cancel]

theorem Flow.jump (c : Flow im base cb) (i j : Nat)
    (dec : Check cb i (.jal .x0 (off (index cb j) - off (index cb i))))
    (pc : s.pc = addrAt cb base i) : Steps im s 1 1 (s.setPC (addrAt cb base j)) := by
  apply checked c dec pc
  rw [Micro.exec,pc,addrAt,target]
  rfl

def branchIndex (cb : Bool) (i : Nat) := if i = 331 then rowIndex cb else index cb

theorem Flow.test (c : Flow im base cb) (i j : Nat) (op : CmpOp) (r q : Reg)
    (dec : Check cb i (.branch op r q (off (index cb j) - off (index cb i))) ∧
      index cb j = branchIndex cb i j ∧ index cb i+1 = branchIndex cb i (i+1))
    (pc : s.pc = addrAt cb base i) :
    Steps im s 1 1 (s.setPC (loc base (branchIndex cb i
      (if op.eval (s.getReg r) (s.getReg q) then j else i+1)))) := by
  apply checked c dec.1 pc
  rw [Micro.exec,pc,addrAt,target,next,dec.2.1,dec.2.2]
  split <;> rfl

end Alias29.U2752.TopCombine
