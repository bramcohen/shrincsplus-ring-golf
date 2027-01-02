import Images2752

/-! Shared HT3 hash code in the keygen and signing images. Offsets in
`code` start at the tip label of `generators/ht3_image_2752.py`. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1600000

/-- The window from tip through the last instruction before twins.
The matched and reduce labels are at byte offsets 136 and 196. -/
def code : List (BitVec 32) := (Keygen.Image2752.treeWords.drop 206).take 77

theorem keygen : CodeAt (images2752.image .keygen) 0x1480 code :=
  CodeAt.sub Keygen.Image2752.tree_at 206 77 (by decide)

theorem signer : CodeAt (images2752.image .sign) 0x5b40 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev tip.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  let e3 : E := (.bin .add (.reg .x4) (.c 32#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.ld (.reg .x4))
  let e6 : E := (.un (.ld .wu 4) e5)
  let e7 : E := (.un (.ld .wu 0) e5)
  let e8 : E := (.bin .sub e6 e7)
  let e9 : E := (.bin .srl e8 (.c 5#64))
  let e10 : E := (.bin .sll e9 (.c 33#64))
  let e11 : E := (.bin .or e4 e10)
  let e12 : E := (.bin .add e2 (.c 16#64))
  let e13 : E := (.ld e12)
  let e14 : E := (.bin .sll e13 (.c 40#64))
  let e15 : E := (.bin .or e11 e14)
  let e16 : E := (.bin .add e2 (.c 40#64))
  let e17 : E := (.ld e16)
  let e18 : E := (.bin .sll e17 (.c 41#64))
  let e19 : E := (.bin .or e15 e18)
  let e20 : E := (.bin .add e2 (.c 64#64))
  let e21 : E := (.ld e20)
  let e22 : E := (.bin .sll e21 (.c 42#64))
  let e23 : E := (.bin .or e19 e22)
  ⟨⟨{ RegFile.init with r8 := e2, r9 := e23, r13 := e22, r17 := e9, r18 := e10 }, [(⟨(some (.reg .x10)), 0#64⟩, e23), (⟨(some (.reg .x10)), 56#64⟩, (.ld (.bin .add e2 (.c 56#64)))), (⟨(some (.reg .x10)), 48#64⟩, (.ld (.bin .add e2 (.c 48#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.ld (.bin .add e2 (.c 32#64)))), (⟨(some (.reg .x10)), 32#64⟩, (.ld (.bin .add e2 (.c 24#64)))), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.bin .add e2 (.c 8#64)))), (⟨(some (.reg .x10)), 16#64⟩, (.ld e2))], [.valid ⟨(some (.reg .x10)), 0#64⟩ 8, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 48#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 56#64⟩, .valid ⟨(some e2), 64#64⟩ 8, .valid ⟨(some (.reg .x10)), 56#64⟩ 8, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 48#64⟩, .valid ⟨(some e2), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .ne ⟨(some e2), 48#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 48#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 48#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e2), 48#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .valid ⟨(some e2), 48#64⟩ 8, .ne ⟨(some e2), 40#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 40#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 40#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e2), 40#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .valid ⟨(some e2), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .ne ⟨(some e2), 32#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 32#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 32#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .valid ⟨(some e2), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .ne ⟨(some e2), 24#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 24#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .valid ⟨(some e2), 24#64⟩ 8, .ne ⟨(some e2), 16#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 16#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .valid ⟨(some e2), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨(some e2), 8#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some e2), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 16#64⟩ 8, .valid ⟨(some e2), 0#64⟩ 8, .valid ⟨(some (.reg .x4)), 0#64⟩ 4, .valid ⟨(some (.reg .x4)), 4#64⟩ 4, .valid ⟨(some (.reg .x4)), 32#64⟩ 8, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 40#64⟩ 4]⟩, (.c 0x1078#64), .fuel, 30, 30⟩
theorem tip : (symRun {noAlias := true} (code.take 30) 4096 30) = some tip.res := by rfl
abbrev pair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x18) (.c 8#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r8 := e1 }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, e1), (⟨(some (.reg .x10)), 32#64⟩, (.ld (.reg .x18))), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.bin .add (.reg .x17) (.c 8#64)))), (⟨(some (.reg .x10)), 16#64⟩, (.ld (.reg .x17))), (⟨(some (.reg .x10)), 0#64⟩, (.ld (.bin .add (.reg .x4) (.c 32#64))))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .ne ⟨(some (.reg .x18)), 8#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨(some (.reg .x18)), 8#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some (.reg .x18)), 8#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some (.reg .x18)), 8#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .valid ⟨(some (.reg .x18)), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .ne ⟨(some (.reg .x18)), 0#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨(some (.reg .x18)), 0#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some (.reg .x18)), 0#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .valid ⟨(some (.reg .x18)), 0#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨(some (.reg .x17)), 8#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨(some (.reg .x17)), 8#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some (.reg .x17)), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 16#64⟩ 8, .ne ⟨(some (.reg .x17)), 0#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .valid ⟨(some (.reg .x17)), 0#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8, .valid ⟨(some (.reg .x4)), 32#64⟩ 8]⟩, (.c 0x1030#64), .fuel, 12, 12⟩
theorem pair : (symRun {noAlias := true} ((code.drop 35).take 12) 4096 12) = some pair.res := by rfl
abbrev tipTail.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r18 := (.c 0#64), r19 := (.c 56#64) }, [], []⟩, (.c 0x1048#64), .jump, 3, 3⟩
theorem tipTail : (symRun {} ((code.drop 31).take 3) 4096 3) = some tipTail.res := by rfl
abbrev pairTail.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.c 56#64) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem pairTail : (symRun {} ((code.drop 48).take 1) 4096 1) = some pairTail.res := by rfl
abbrev reduce.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sub (.c 64#64) (.reg .x19))
  let e3 : E := (.bin .sll e1 e2)
  let e4 : E := (.bin .srl e3 e2)
  ⟨⟨{ RegFile.init with r13 := (.ld (.reg .x12)), r14 := e4, r15 := (.bin .or (.bin .sll (.bin .remu (.ld (.bin .add (.reg .x12) (.c 16#64))) (.reg .x27)) (.reg .x19)) e4), r16 := e2 }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x1028#64), .fuel, 10, 13⟩
theorem reduce : (symRun {} ((code.drop 49).take 10) 4096 10) = some reduce.res := by rfl

/-- A source region of the tree, aligned and disjoint from the packet
and reply at 0x2000..0x205f. -/
structure Span (p : Word) (size : Nat) : Prop where
  lo : 0x2060 ≤ p.toNat
  hi : p.toNat + size ≤ MEMORY_BYTES
  align : p.toNat % 8 = 0

variable {p : Word} {n : Nat}

theorem Span.valid (h : Span p n) (d : Word) (w : Nat)
    (fits : d.toNat + w ≤ n) (aligned : d.toNat % w = 0)
    (width : w = 4 ∨ w = 8) : accessValid (p + d) w = true := by
  obtain ⟨_, hi, al⟩ := h
  have small : MEMORY_BYTES < 2^64 := by decide
  rw [accessValid, rangeValid, BitVec.toNat_add_of_lt (by omega),
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rcases width with rfl | rfl <;> constructor <;> omega

theorem Span.ne (h : Span p n) (d a : Word)
    (fits : d.toNat ≤ n) (low : a.toNat < 0x2060) : p + d ≠ a := by
  obtain ⟨lo, hi, _⟩ := h
  have small : MEMORY_BYTES < 2^64 := by decide
  intro he
  rw [← he, BitVec.toNat_add_of_lt (by omega)] at low
  omega

structure Ports (s : MachineState) : Prop where
  mode : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  bytes : s.getReg .x11 = 64
  dst : s.getReg .x12 = 0x2040
  radix : s.getReg .x27 = 131

def triple (s : MachineState) : Word :=
  (extractWord32 (s.getMem (s.getReg .x4 + 40)) 0).zeroExtend 64

structure TipReady (s : MachineState) : Prop extends Ports s where
  nodeFrame : Span (s.getReg .x4) 64
  nodes : Span (triple s) 72

structure PairReady (s : MachineState) : Prop extends Ports s where
  nonroot : s.getReg .x4 ≠ s.getReg .x6
  nodeFrame : Span (s.getReg .x4) 64
  left : Span (s.getReg .x17) 16
  right : Span (s.getReg .x18) 16

variable {s : MachineState} {im : Image} {base : Word}

theorem TipReady.valid (h : TipReady s) : tip.res.obligs s := by
  simp only [Result.obligs, tip.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, UnOp.eval,
    BinOp.eval, LoadKind.fromWord, h.src]
  have span : Span ((extractWord32 (s.getMem (s.getReg .x4 + 40#64)) (0/4)).zeroExtend 64) 72 :=
    h.nodes
  repeat' with_reducible apply And.intro
  all_goals first
    | with_reducible exact h.nodeFrame.align
    | with_reducible apply span.ne
    | with_reducible apply span.valid
    | with_reducible apply h.nodeFrame.valid
    | skip
  all_goals decide

theorem PairReady.valid (h : PairReady s) : pair.res.obligs s := by
  simp only [Result.obligs, pair.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.src]
  repeat' with_reducible apply And.intro
  all_goals first
    | with_reducible apply h.left.ne
    | with_reducible apply h.right.ne
    | with_reducible apply h.left.valid
    | with_reducible apply h.right.valid
    | with_reducible apply h.nodeFrame.valid
    | skip
  all_goals decide

def tipState (s : MachineState) (b : Word) := tip.res.st.toState s (b+120)
def pairState (s : MachineState) (b : Word) := pair.res.st.toState s (b+188)

theorem TipReady.prep (h : TipReady s) (block : CodeAt im base code) (pc : s.pc = base) :
    Steps im s 30 30 (tipState s base) := by
  have run := symRun_reloc tip rfl (CodeAt.sub block 0 30 (by decide)) s
    (pc.trans (BitVec.add_zero _).symm) h.valid
  rw [bv_reloc_off _ _ _ 120 (by simp [tip.res, E.eval])] at run
  exact run

/-- Instructions used by a matched pair. The owner and lower trees
have a different tip prefix and a different jump to the root offer. -/
structure PairBlock (im : Image) (base : Word) : Prop where
  branch : ∀ s : MachineState, s.pc = base+136 →
    ∃ off, fetch im s = some (.base (.BEQ .x4 .x6 off))
  prepare : CodeAt im (base+140) ((code.drop 35).take 12)
  hash : ∀ s : MachineState, s.pc = base+188 → fetch im s = some (.base .ECALL)
  tail : CodeAt im (base+192) ((code.drop 48).take 1)
  reduce : CodeAt im (base+196) ((code.drop 49).take 10)
  store : CodeAt im (base+236) ((code.drop 59).take 18)

theorem PairBlock.full (h : CodeAt im base code) : PairBlock im base :=
  ⟨fun s pc => ⟨512,(CodeAt.fetch_at h 34 _ rfl s pc).trans rfl⟩,
    CodeAt.sub h 35 12 (by decide),
    fun s pc => (CodeAt.fetch_at h 47 0x73 rfl s pc).trans decode_ecall,
    CodeAt.sub h 48 1 (by decide),CodeAt.sub h 49 10 (by decide),
    CodeAt.sub h 59 18 (by decide)⟩

theorem PairReady.prep_shared (h : PairReady s) (block : PairBlock im base) (pc : s.pc = base+136) :
    Steps im s 13 13 (pairState s base) := by
  obtain ⟨off,branch⟩ := block.branch s pc
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 off)) = some (s.setPC (base+140)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, pc,
      BitVec.add_assoc, beq_false_of_ne h.nonroot, Bool.false_eq_true, if_false]
    rfl
  have run := symRun_reloc pair rfl block.prepare (s.setPC (base+140))
    rfl ((Oblig.all_setPC s _ _).mpr h.valid)
  rw [bv_reloc_off _ _ _ 188 (by simp [pair.res, E.eval]), SymState.toState_setPC_base] at run
  exact .step branch step run

theorem PairReady.prep (h : PairReady s) (block : CodeAt im base code) (pc : s.pc = base+136) :
    Steps im s 13 13 (pairState s base) :=
  h.prep_shared (.full block) pc

#print axioms keygen
#print axioms signer
#print axioms TipReady.prep
#print axioms PairReady.prep
end Alias29.U2752.TopHash
