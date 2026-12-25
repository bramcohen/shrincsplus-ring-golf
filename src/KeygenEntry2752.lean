import InputLayout2752

/-! Section 3.2. A sufficient entry block for the keygen tree call.

The argument values and the eight-step budget come from
`Alias29PkExecution.Invocation` and `entry`. The seven independent writes
may appear in any order. The last instruction is a PC-relative JAL.
The image must supply a matching block at 4096. No image bytes or order
of writes are inferred from the older invocation. -/

namespace Alias29.U2752.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

inductive Arg where
  | layer | index | heap | left | right | metaPtr | profile
  deriving DecidableEq

namespace Arg

def reg : Arg → Reg
  | layer => .x10
  | index => .x11
  | heap => .x12
  | left => .x13
  | right => .x14
  | metaPtr => .x15
  | profile => .x16

def value (sp : Word) : Arg → Word
  | layer => 3
  | index => 0
  | heap => 327680
  | left | right => -1
  | metaPtr => sp
  | profile => sp + 128

def instruction : Arg → Instruction
  | layer => .base (.ADDI .x10 .x0 3)
  | index => .base (.ADDI .x11 .x0 0)
  | heap => .base (.LUI .x12 80)
  | left => .base (.ADDI .x13 .x0 (-1))
  | right => .base (.ADDI .x14 .x0 (-1))
  | metaPtr => .base (.ADDI .x15 .x2 0)
  | profile => .base (.ADDI .x16 .x2 128)

private def write (a : Arg) (s : MachineState) : MachineState :=
  (s.setReg a.reg (value (s.getReg .x2) a)).setPC (s.pc + 4)

private theorem step {kg : Image} {s : MachineState} (a : Arg)
    (h : fetch kg s = some a.instruction) : Steps kg s 1 1 (a.write s) := by
  have hs : ordinaryStep s a.instruction = some (a.write s) := by
    cases a <;> simp [instruction, ordinaryStep, memoryArgumentsValid,
      memAccess, execInstrBr, write, reg, value, signExtend12, MachineState.getReg]
  exact (Steps.step h hs (.refl _)).of_eq rfl (by cases a <;> rfl)

private theorem sp (a : Arg) (s : MachineState) : (a.write s).getReg .x2 = s.getReg .x2 := by
  cases a <;> rfl

/-- Once the head instruction has run, every argument absent from the
remaining suffix already has the value required at the call. -/
private theorem advance {a : Arg} {xs : List Arg} {s : MachineState}
    (ready : ∀ b ∉ a :: xs, s.getReg b.reg = value (s.getReg .x2) b) :
    ∀ b ∉ xs, (a.write s).getReg b.reg = value ((a.write s).getReg .x2) b := by
  intro b hb
  rw [a.sp, write, MachineState.getReg_setPC]
  by_cases same : a = b
  · subst b
    exact MachineState.getReg_setReg_eq (by cases a <;> decide)
  · have ne : a.reg ≠ b.reg := by
      cases a <;> cases b <;> first | exact absurd rfl same | decide
    rw [MachineState.getReg_setReg_ne _ _ _ _ ne]
    exact ready b (by simp [Ne.symm same, hb])

end Arg

/-- The code words must be present and decode to precisely these instructions. -/
def Decoded (kg : Image) (pc : Word) (ops : List Instruction) : Prop :=
  ∃ words, CodeAt kg pc words ∧ words.map decodeInstruction = ops.map some

private theorem Decoded.next {kg : Image} {pc : Word} {op : Instruction}
    {ops : List Instruction} (block : Decoded kg pc (op :: ops))
    (s : MachineState) (atPc : s.pc = pc) :
    fetch kg s = some op ∧ Decoded kg (pc+4) ops := by
  obtain ⟨words, code, dec⟩ := block
  cases words with
  | nil => simp at dec
  | cons w ws =>
    obtain ⟨h, tail⟩ := List.cons.inj dec
    exact ⟨(code.fetch _ atPc).trans h, ws, code.tail, tail⟩

def operations (args : List Arg) (off : BitVec 21) :=
  args.map Arg.instruction ++ [.base (.JAL .x1 off)]

/-- Seven argument writes from x0, x2 or an upper immediate, then a
JAL that saves its return address in x1. The target is checked separately
when the tree code is supplied. -/
def Entry (kg : Image) (off : BitVec 21) : Prop :=
  ∃ args : List Arg, args.Perm [.layer, .index, .heap, .left, .right, .metaPtr, .profile] ∧
    Decoded kg 4096 (operations args off)

variable {kg sg vf : Image} {off : BitVec 21} {s t : MachineState}

private theorem setup {args : List Arg} {pc : Word}
    (code : Decoded kg pc (operations args off)) (here : s.pc = pc)
    (ready : ∀ a ∉ args, s.getReg a.reg = Arg.value (s.getReg .x2) a) :
    ∃ t, Steps kg s args.length args.length t ∧
      t.pc = pc + BitVec.ofNat 64 (4 * args.length) ∧
      t.mem = s.mem ∧ t.getReg .x2 = s.getReg .x2 ∧
      (∀ a, t.getReg a.reg = Arg.value (s.getReg .x2) a) ∧
      fetch kg t = some (.base (.JAL .x1 off)) := by
  induction args generalizing s pc with
  | nil =>
    exact ⟨s, .refl _, by simpa using here, rfl, rfl, fun a => ready a (by simp),
      (Decoded.next code s here).1⟩
  | cons a xs ih =>
    obtain ⟨read, rest⟩ := Decoded.next code s here
    have move : (a.write s).pc = pc + 4 := by change s.pc + 4 = _; rw [here]
    obtain ⟨t, run, atEnd, mem, sp, values, jump⟩ := ih rest move (Arg.advance ready)
    refine ⟨t, ((a.step read).trans run).of_eq (by simp [Nat.add_comm]) (by simp [Nat.add_comm]),
      ?_, ?_, sp.trans (a.sp _), ?_, jump⟩
    · rw [atEnd, List.length_cons, Nat.mul_succ, Nat.add_comm _ 4, BitVec.ofNat_add,
        BitVec.add_assoc]
      rfl
    · exact mem.trans (by cases a <;> rfl)
    · simpa only [a.sp] using values

/-- The tree starts at the target relative to the JAL at 4124. The link
register points to the next instruction. The data pointers follow the
loaded image, even when its data region moves. -/
structure Invocation (kg : Image) (off : BitVec 21) (sk : SecretKey)
    (s t : MachineState) : Prop where
  pc : t.pc = 4124#64 + signExtend21 off
  ret : t.getReg .x1 = 4128#64
  sp : t.getReg .x2 = BitVec.ofNat 64 (dataBase kg)
  layer : t.getReg .x10 = 3
  index : t.getReg .x11 = 0
  heap : t.getReg .x12 = 327680
  left : t.getReg .x13 = -1
  right : t.getReg .x14 = -1
  metaPtr : t.getReg .x15 = BitVec.ofNat 64 (dataBase kg)
  profile : t.getReg .x16 = BitVec.ofNat 64 (dataBase kg + 128)
  mem : t.mem = s.mem
  key : readBuffer t 0 32 = sk
  data : ∀ j (hj : j < kg.data.length),
    t.getByte (BitVec.ofNat 64 (dataBase kg + j)) = kg.data[j]
  zero : ∀ a : Word, 32 ≤ a.toNat → a.toNat < dataBase kg → t.getMem a = 0

/-- Eight ordinary instructions from the contest loader. No condition on
the signing or verification image is needed. This stops before executing
the first instruction of the tree. -/
theorem Entry.run (entry : Entry kg off) (size : kg.byteSize < MAX_PROGRAM_BYTES)
    (sk : SecretKey) :
    ∃ t, Steps kg (initialState (submission kg sg vf) .keygen sk) 8 8 t ∧
      Invocation kg off sk (initialState (submission kg sg vf) .keygen sk) t := by
  let s := initialState (submission kg sg vf) .keygen sk
  have init : Loaded .keygen kg sk s :=
    loaded (kg := kg) (sg := sg) (vf := vf) .keygen sk size
  obtain ⟨args, perm, block⟩ := entry
  have all (a : Arg) : a ∈ args := perm.mem_iff.mpr (by cases a <;> simp)
  obtain ⟨u, prefixRun, pc, mem, sp, argsAt, call⟩ := setup block init.pc
    (fun a ha => (ha (all a)).elim)
  have len : args.length = 7 := perm.length_eq
  rw [len] at prefixRun pc
  have jump : u.pc = 4124#64 := pc
  let t := (u.setReg .x1 (u.pc + 4)).setPC (u.pc + signExtend21 off)
  have last : Steps kg u 1 1 t := .step call (by rfl) (.refl _)
  have arg (a : Arg) : u.getReg a.reg = Arg.value (BitVec.ofNat 64 (dataBase kg)) a :=
    (argsAt a).trans (congrArg (fun p => Arg.value p a) init.sp)
  have same : t.mem = s.mem := mem
  have bytes (a : Word) : t.getByte a = s.getByte a := by
    simp only [MachineState.getByte, MachineState.getMem, same]
  refine ⟨t, prefixRun.trans last, ?_, ?_, sp.trans init.sp, arg .layer, arg .index, arg .heap,
    arg .left, arg .right, arg .metaPtr, ?_, same, ?_, ?_, ?_⟩
  · exact congrArg (· + signExtend21 off) jump
  · exact congrArg (· + 4#64) jump
  · rw [BitVec.ofNat_add]
    exact arg .profile
  · have key : readBuffer s 0 32 = sk := init.inputs
    simpa only [readBuffer, bytes] using key
  · intro j hj
    rw [bytes]
    exact init.data j hj
  · intro a lo hi
    rw [MachineState.getMem, same]
    exact init.zero a lo hi

variable {sk : SecretKey}

/-- The profile pointer can be used for any byte that lies in the
embedded profile. There is no assumption on the contents. -/
theorem Invocation.profile_byte (inv : Invocation kg off sk s t)
    (j : Nat) (hj : 128 + j < kg.data.length) :
    t.getByte (t.getReg .x16 + BitVec.ofNat 64 j) = kg.data[128 + j] := by
  rw [inv.profile, ← BitVec.ofNat_add, Nat.add_assoc]
  exact inv.data _ hj

theorem dataBase_reference_iff (kg : Image) :
    dataBase kg = 16776448 ↔ 753 ≤ kg.data.length ∧ kg.data.length ≤ 768 := by
  unfold dataBase MEMORY_BYTES
  omega

/-- These parameters recover the older invocation addresses. The tree
address 8348 is the start of `Alias29ColumnKG.at_setup`. -/
theorem Invocation.reference_addresses (inv : Invocation kg 4224 sk s t)
    (len : 753 ≤ kg.data.length ∧ kg.data.length ≤ 768) :
    t.pc = 8348#64 ∧ t.getReg .x2 = 16776448#64 ∧
    t.getReg .x15 = 16776448#64 ∧ t.getReg .x16 = 16776576#64 := by
  rw [inv.pc, inv.sp, inv.metaPtr, inv.profile, (dataBase_reference_iff kg).mpr len]
  decide

#print axioms Entry.run
#print axioms Invocation.profile_byte
#print axioms dataBase_reference_iff
#print axioms Invocation.reference_addresses

end Alias29.U2752.Keygen
