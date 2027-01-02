import VerifierSibling2752
import VerifierTopSteps

/-! The 13-word block shared by the verifier's path loops and final
handoffs. The low bit of x22 selects one of two four-move sequences. -/
namespace Alias29.U2752.Verifier.Order
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair Nodes)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def part (i n : ℕ) := (orderPair.drop i).take n
abbrev select.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x22) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0, r14 := (.c 0#64), r17 := (.c 0#64) }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0x1024#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem select : (symRun {} (part 0 4) 4096 4) = some select.res := by rfl
abbrev swap.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.reg .x6), r13 := (.reg .x7), r15 := (.reg .x20), r16 := (.reg .x21) }, [], []⟩, (.c 0x1024#64), .jump, 5, 5⟩
theorem swap : (symRun {} (part 4 5) 4096 5) = some swap.res := by rfl
abbrev keep.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.reg .x20), r13 := (.reg .x21), r15 := (.reg .x6), r16 := (.reg .x7) }, [], []⟩, (.c 0x1010#64), .fuel, 4, 4⟩
theorem keep : (symRun {} (part 9 4) 4096 4) = some keep.res := by rfl

def scratch : List Reg := [.x5,.x12,.x13,.x14,.x15,.x16,.x17]
def cost (dir : Word) := if dir.toNat % 2 = 0 then 8 else 9

def children (s : MachineState) : Pair :=
  Last.ordered (s.getReg .x22) (BitVec.ofNat 128 (Sibling.current s))
    (BitVec.ofNat 128 (Sibling.value s))

/-- Four child limbs in the order used by a draw. A parent merge also
consumes the two zero high bits. -/
structure PairAt (s : MachineState) (p : Pair) : Prop extends Nodes s p where
  left : s.getReg .x14 = 0
  right : s.getReg .x17 = 0

structure ResultAt (s t : MachineState) : Prop extends PairAt t (children s) where
  pc : t.pc = s.pc + 52
  regs : RegsPreserved scratch s t
  mem : ∀ a, t.getMem a = s.getMem a

variable {im : Image} {s t : MachineState} {p : Pair}

theorem PairAt.keep (a : PairAt s p) {rs : List Reg} (r : RegsPreserved rs s t)
    (ok : ∀ i ∈ ([.x12,.x13,.x14,.x15,.x16,.x17] : List Reg), i ∉ rs) : PairAt t p :=
  ⟨⟨(r _ (ok _ (by decide))).trans a.lo0, (r _ (ok _ (by decide))).trans a.hi0,
    (r _ (ok _ (by decide))).trans a.lo1, (r _ (ok _ (by decide))).trans a.hi1⟩,
    (r _ (ok _ (by decide))).trans a.left, (r _ (ok _ (by decide))).trans a.right⟩

/-- No bound on the index or the two input nodes is needed for the
ordering itself. One route takes an extra unconditional jump. -/
theorem run (code : CodeAt im s.pc orderPair) :
    let n := cost (s.getReg .x22)
    ∃ t, Steps im s n n t ∧ ResultAt s t := by
  have front : CodeAt im s.pc (part 0 4) := by
    have h := CodeAt.sub code 0 4 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h
    exact h
  have start := symRun_reloc select rfl front s rfl trivial
  have branch : select.res.pc.eval s =
      if (s.getReg .x22).toNat % 2 = 0 then 4132 else 4112 := by
    change (if (s.getReg .x22 &&& 1#64) == 0#64 then (4132 : Word) else 4112) = _
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and,
      show (1#64).toNat = 1 by rfl, show (0#64).toNat = 0 by rfl, Nat.and_one_is_mod]
  obtain ⟨xlo,xhi⟩ := Last.limbs (s.getReg .x20) (s.getReg .x21) (Sibling.current s) rfl
  obtain ⟨ylo,yhi⟩ := Last.limbs (s.getReg .x6) (s.getReg .x7) (Sibling.value s) rfl
  rw [branch] at start
  dsimp only [cost]
  split
  · rename_i even
    rw [if_pos even, bv_reloc_eq _ 4132 36 rfl] at start
    let u := select.res.st.toState s (s.pc + 36)
    have tail := symRun_reloc keep rfl (CodeAt.sub code 9 4 (by decide)) u rfl trivial
    refine ⟨_, start.trans tail, ⟨?_, bv_reloc_off _ _ 4112 _ rfl, ?_, fun _ => rfl⟩⟩
    · rw [children, Last.ordered, if_pos even]
      exact ⟨⟨xlo,xhi,ylo,yhi⟩,rfl,rfl⟩
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · rename_i odd
    rw [if_neg odd, bv_reloc_eq _ 4112 16 rfl] at start
    let u := select.res.st.toState s (s.pc + 16)
    have tail := symRun_reloc swap rfl (CodeAt.sub code 4 5 (by decide)) u rfl trivial
    refine ⟨_, start.trans tail, ⟨?_, bv_reloc_off _ _ 4132 _ rfl, ?_, fun _ => rfl⟩⟩
    · rw [children, Last.ordered, if_neg odd]
      exact ⟨⟨ylo,yhi,xlo,xhi⟩,rfl,rfl⟩
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl

#print axioms PairAt.keep
#print axioms run
end Alias29.U2752.Verifier.Order
