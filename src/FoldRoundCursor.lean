import FoldRoundChain

/-! §3.4. Turn the remaining count into a descending halfword cursor
before the first loop test. The caller supplies the row base in x8.
The transformation also works for an empty digit, with no table read. -/

namespace Alias29.U2752.FoldRound.Cursor
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000

/-- SLLI x16,x16,1 and ADD x16,x8,x16. -/
def init : List (BitVec 32) := [0x00181813, 0x01040833]

abbrev first.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r16 := (.bin .add (.reg .x8) (.bin .sll (.reg .x16) (.c 1#64))) }, [], []⟩, (.c 0x1008#64), .endOfCode, 2, 2⟩
theorem first : (symRun {} init 0x1000#64 3) = some first.res := by rfl

def started (s : MachineState) := first.res.st.toState s (s.pc + 8#64)

variable {im : Image} {s : MachineState} {g : Plan} {st stop : Nat}

theorem pc : (started s).pc = s.pc + 8#64 := rfl

theorem regs : RegsPreserved [.x16] s (started s) := SymState.regsPreserved rfl _ _

theorem mem (w : Word) : (started s).getMem w = s.getMem w := rfl

theorem count {n : Nat} (h : s.getReg .x16 = BitVec.ofNat 64 n) :
    (started s).getReg .x16 = s.getReg .x8 + BitVec.ofNat 64 (2*n) := by
  change s.getReg .x8 + (s.getReg .x16 <<< (1 : Nat)) = _
  rw [h, BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

theorem steps (hc : CodeAt im s.pc init) : Steps im s 2 2 (started s) := by
  have run := symRun_reloc first rfl hc s rfl True.intro
  rw [show first.res.pc.eval s = 0x1000#64 + 8#64 by rfl, bv_reloc_pc0] at run
  exact run

theorem setup (hc : CodeAt im s.pc init) (hs : Ready g st stop s) :
    Steps im s 2 2 (started s) ∧ Ready g st stop (started s) (some (s.getReg .x8)) := by
  obtain ⟨x, hx⟩ := hs.state
  refine ⟨steps hc, ⟨x, ?_⟩, ?_⟩
  · exact ⟨hx.node, hx.mode, hx.len, hx.dst, hx.hdr, count hx.count, hx.radix, hx.delta⟩
  · intro j lo hi
    have h := hs.pool j lo hi
    exact ⟨h.bits, h.indexWord, h.left0, h.left1, h.right0, h.right1⟩

theorem layout {tail : List (BitVec 32)} (hc : CodeAt im s.pc (init ++ tail)) :
    CodeAt im s.pc init ∧ CodeAt im (started s).pc tail := by
  have hd := CodeAt.sub hc 0 init.length (by simp)
  have tl := CodeAt.sub hc init.length tail.length (by simp)
  rw [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_left] at hd
  rw [List.drop_left, List.take_length] at tl
  exact ⟨hd, tl⟩

#print axioms pc
#print axioms regs
#print axioms mem
#print axioms count
#print axioms steps
#print axioms setup
#print axioms layout
end Alias29.U2752.FoldRound.Cursor
