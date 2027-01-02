import Alias29PkQueries
import Alias29StartBase
import Keygen2752

/-! §3.2. A relocatable reference block for the three calls in `Pk.root`.

The first two HASH destinations are the four payload words of the next
request. The machine takes the query from the state before `writeHash`.
Only the header changes between those calls. The last answer goes to
4160 for packing. A candidate still needs a code match or a separate path. -/

namespace Alias29.U2752.Keygen.RootPackets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk
set_option autoImplicit false
set_option maxRecDepth 6400

/-- x12, x13, x15, x16 are the four node limbs in the merge request. -/
def code : List (BitVec 32) := [
  0x00001537,  -- lui  x10, 1
  0x04000593,  -- addi x11, x0, 64
  0x00000293,  -- addi x5, x0, 0
  0x40002337,  -- lui  x6, 0x40002
  0x90030313,  -- addi x6, x6, -1792
  0x00131313,  -- slli x6, x6, 1       (0x80003200)
  0x00653023,  -- sd   x6,   0(x10)
  0x00053423,  -- sd   x0,   8(x10)
  0x00c53823,  -- sd   x12, 16(x10)
  0x00d53c23,  -- sd   x13, 24(x10)
  0x02f53023,  -- sd   x15, 32(x10)
  0x03053423,  -- sd   x16, 40(x10)
  0x02053823,  -- sd   x0,  48(x10)
  0x02053c23,  -- sd   x0,  56(x10)
  0x00500a93,  -- addi x21, x0, 5
  0x01365a13,  -- srli x20, x12, 19
  0x0137d393,  -- srli x7, x15, 19
  0x007a0a33,  -- add  x20, x20, x7
  0x0356f3b3,  -- remu x7, x13, x21
  0x03587633,  -- remu x12, x16, x21
  0x00c383b3,  -- add  x7, x7, x12
  0x00139393,  -- slli x7, x7, 1
  0x007a0a33,  -- add  x20, x20, x7
  0x035a7a33,  -- remu x20, x20, x21
  0x01050613,  -- addi x12, x10, 16
  0x00000073,  -- HASH merge
  0x40030313,  -- addi x6, x6, 1024
  0x40030313,  -- addi x6, x6, 1024    (0x80003a00)
  0x00653023,  -- sd   x6, 0(x10)
  0x00000073,  -- HASH repeat 0
  0x01551393,  -- slli x7, x10, 21     (2^33)
  0x00730333,  -- add  x6, x6, x7
  0x00653023,  -- sd   x6, 0(x10)
  0x04050613,  -- addi x12, x10, 64
  0x00000073]  -- HASH repeat 1

abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x13) (.c 5#64))
  let e1 : E := (.bin .remu (.reg .x16) (.c 5#64))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .sll e2 (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.c 0x80003200#64), r7 := e3, r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1010#64), r20 := (.bin .remu (.bin .add (.bin .add (.bin .srl (.reg .x12) (.c 19#64)) (.bin .srl (.reg .x15) (.c 19#64))) e3) (.c 5#64)), r21 := (.c 5#64) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1028#64⟩, (.reg .x16)), (⟨none, 0x1020#64⟩, (.reg .x15)), (⟨none, 0x1018#64⟩, (.reg .x13)), (⟨none, 0x1010#64⟩, (.reg .x12)), (⟨none, 0x1008#64⟩, (.c 0#64)), (⟨none, 0x1000#64⟩, (.c 0x80003200#64))], []⟩, (.c 0x1064#64), .fuel, 25, 34⟩
theorem init : (symRun {} (code.take 25) 4096#64 25) = some init.res := by rfl
abbrev next0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 0x800#64))
  ⟨⟨{ RegFile.init with r6 := e0 }, [(⟨(some (.reg .x10)), 0#64⟩, e0)], [.valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem next0 : (symRun {} ((code.drop 26).take 3) 4096#64 3) = some next0.res := by rfl
abbrev next1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x10) (.c 21#64))
  let e1 : E := (.bin .add (.reg .x6) e0)
  ⟨⟨{ RegFile.init with r6 := e1, r7 := e0, r12 := (.bin .add (.reg .x10) (.c 64#64)) }, [(⟨(some (.reg .x10)), 0#64⟩, e1)], [.valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x1010#64), .fuel, 4, 4⟩
theorem next1 : (symRun {} ((code.drop 30).take 4) 4096#64 4) = some next1.res := by rfl

abbrev Pair := Node × Node

structure Nodes (s : MachineState) (p : Pair) : Prop where
  lo0 : s.getReg .x12 = nodeLo0 p.1
  hi0 : s.getReg .x13 = nodeLo1 p.1
  lo1 : s.getReg .x15 = nodeLo0 p.2
  hi1 : s.getReg .x16 = nodeLo1 p.2

def clobbered : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x20, .x21]

structure Frame (s t : MachineState) : Prop where
  regs : RegsPreserved clobbered s t
  mem : ∀ a : Word, a.toNat < 4096 ∨ 4192 ≤ a.toNat → t.getMem a = s.getMem a

variable {s t u : MachineState} {p : Pair} {base : Word} {im : Image}

theorem Frame.trans (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), fun w h => (b.mem w h).trans (a.mem w h)⟩

private theorem state_frame (st : SymState) (s : MachineState) (pc : Word)
    (regs : regFilePreserved clobbered st.regs = true)
    (mem : ∀ kv ∈ st.mem, 4096 ≤ (kv.1.eval s).toNat ∧ (kv.1.eval s).toNat < 4192) :
    Frame s (st.toState s pc) := by
  refine ⟨SymState.regsPreserved regs s pc, ?_⟩
  intro a ha
  rw [SymState.toState_getMem]
  apply memEval_frame
  intro kv h eq
  have := mem kv h
  rw [eq] at ha
  omega

private theorem answer_frame (dst : t.getReg .x12 = 4112 ∨ t.getReg .x12 = 4160)
    (a : BitVec 256) : Frame t (writeHash t a) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro w hw
  have ne (d : Word) (lo : 4096 ≤ d.toNat) (hi : d.toNat < 4192) : (w == d) = false := by
    apply beq_false_of_ne
    intro eq
    rw [eq] at hw
    omega
  rcases dst with h|h <;>
    simp only [writeHash, h, MachineState.writeWords, MachineState.setMem, MachineState.setPC,
      MachineState.getMem] <;>
    repeat' first | rw [ne _ (by decide) (by decide)] | rw [if_neg (by decide)]

/-- Local form of `Alias29PkMath.residue_sum`. That module currently
reaches excluded tables through the startup image. Bits above the low
limb contribute with coefficient 2^45 mod 5 = 2. -/
private theorem residue (x y : Node) :
    rv64_remu (((nodeLo0 x >>> 19) + (nodeLo0 y >>> 19)) +
      ((rv64_remu (nodeLo1 x) 5#64 + rv64_remu (nodeLo1 y) 5#64) <<< 1)) 5#64 =
      BitVec.ofNat 64 (pkSumOf x y) := by
  apply BitVec.eq_of_toNat_eq
  have h (z : Node) : z.toNat / 524288 =
      z.toNat % 2^64 / 524288 + 2^45 * (z.toNat / 2^64) := by omega
  have r (z : Node) : z.toNat / 524288 % 5 =
      (z.toNat % 2^64 / 524288 + 2 * (z.toNat / 2^64 % 5)) % 5 := by
    rw [h, Nat.add_mod, Nat.mul_mod, show 2^45 % 5 = 2 by decide, ← Nat.add_mod]
  conv_rhs => rw [pkSumOf, Nat.add_mod, r, r, ← Nat.add_mod]
  have rem (a : Word) : (rv64_remu a 5#64).toNat = a.toNat % 5 := rv64_remu_toNat _ _ (by decide)
  simp only [rem, nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, BitVec.toNat_add,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, pow_zero, Nat.div_one]
  have := x.isLt
  have := y.isLt
  rw [Nat.mod_eq_of_lt (a := _ % 5) (by omega)]
  congr 1
  rw [Nat.mod_eq_of_lt (a := x.toNat / 2^64) (by omega),
    Nat.mod_eq_of_lt (a := y.toNat / 2^64) (by omega),
    Nat.mod_eq_of_lt (a := _ / 2^19 + _ / 2^19) (by omega),
    Nat.mod_eq_of_lt (a := _ % 5 + _ % 5) (by omega),
    Nat.mod_eq_of_lt (a := _ * 2^1) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Registers and zero padding shared by all three requests. -/
structure Ready (s : MachineState) (p : Pair) : Prop where
  mode : s.getReg .x5 = 0
  src : s.getReg .x10 = 4096
  bytes : s.getReg .x11 = 64
  sum : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2)
  five : s.getReg .x21 = 5
  z1 : s.getMem 4104 = 0
  z6 : s.getMem 4144 = 0
  z7 : s.getMem 4152 = 0

/-- The previous answer now occupies words 2 through 5. -/
structure Reply (s : MachineState) (p : Pair) (tag : Word) (a : BitVec 256) : Prop
    extends Ready s p where
  prev : s.getReg .x6 = tag
  dst : s.getReg .x12 = 4112
  w2 : s.getMem 4112 = a.extractLsb' 0 64
  w3 : s.getMem 4120 = a.extractLsb' 64 64
  w4 : s.getMem 4128 = a.extractLsb' 128 64
  w5 : s.getMem 4136 = a.extractLsb' 192 64

/-- Ordinary instructions up to the HASH instruction, with its address,
input bytes and argument checks. -/
structure Call (im : Image) (s t : MachineState) (p : Pair) (q : Query)
    (pc tag dst : Word) (steps cycles : Nat) : Prop extends Ready t p where
  run : Steps im s steps cycles t
  atPc : t.pc = pc
  header : t.getReg .x6 = tag
  output : t.getReg .x12 = dst
  op : fetch im t = some (.base .ECALL)
  valid : hashArgumentsValid t = true
  input : hashInput t = q
  frame : Frame s t

variable {q : Query} {pc tag : Word} {k c : Nat}

theorem Call.reply (call : Call im s t p q pc tag 4112 k c) (a : BitVec 256) :
    (writeHash t a).pc = pc + 4 ∧ Reply (writeHash t a) p tag a ∧ Frame s (writeHash t a) := by
  refine ⟨congrArg (· + 4) call.atPc, ⟨?_, call.header, call.output, ?_, ?_, ?_, ?_⟩,
    call.frame.trans (answer_frame (.inl call.output) a)⟩
  · refine ⟨call.mode, call.src, call.bytes, call.sum, call.five, ?_, ?_, ?_⟩
    all_goals rw [writeHash, call.output]
    exacts [call.z1, call.z6, call.z7]
  all_goals rw [writeHash, call.output]; rfl

structure PackInput (s : MachineState) (p : Pair) (a : BitVec 256) : Prop where
  dst : s.getReg .x12 = 4160
  sum : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2)
  five : s.getReg .x21 = 5
  answer : ∀ i < 4, s.getMem (4160#64 + BitVec.ofNat 64 (8*i)) = a.extractLsb' (64*i) 64

theorem Call.pack (call : Call im s t p q pc tag 4160 k c) (a : BitVec 256) :
    (writeHash t a).pc = pc + 4 ∧ PackInput (writeHash t a) p a ∧ Frame s (writeHash t a) := by
  refine ⟨congrArg (· + 4) call.atPc, ⟨call.output, call.sum, call.five, ?_⟩,
    call.frame.trans (answer_frame (.inr call.output) a)⟩
  intro i hi
  rw [writeHash, call.output]
  interval_cases i <;> rfl

theorem merge_call (block : CodeAt im base code) (here : s.pc = base) (input : Nodes s p) :
    ∃ t, Call im s t p (merge p) (base+100) 0x80003200 4112 25 34 := by
  let t := init.res.st.toState s (base+100)
  have guard : Ready t p := by
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    simp only [t, SymState.toState_getReg, init.res, RegFile.get, E.eval, BinOp.eval,
      input.lo0, input.lo1, input.hi0, input.hi1]
    exact residue _ _
  refine ⟨t, guard, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have run := symRun_reloc init rfl (CodeAt.sub block 0 25 (by decide)) s
      (here.trans (BitVec.add_zero _).symm) True.intro
    rw [show init.res.pc.eval s = 4096#64 + 100#64 by rfl, BitVec.add_zero, bv_reloc_pc0] at run
    exact run
  · exact (CodeAt.fetch_at block 25 0x73 rfl t rfl).trans decode_ecall
  · exact hashArgumentsValid_of t 4096 4112 1 rfl rfl rfl le_rfl
      (by decide) (by decide) (by decide) (by decide)
  · apply hashInput_eq_mkQuery t 4096 1 le_rfl _ rfl rfl (by decide) (by decide)
    intro j hj
    interval_cases j
    exacts [rfl, rfl, input.lo0, input.hi0, input.lo1, input.hi1, rfl, rfl]
  · exact state_frame _ _ _ rfl (by simp [init.res, Addr.eval])

/-- Reuse the reply in place. Only the first word is stored again. -/
private theorem retag {a : BitVec 256} (old : Reply s p tag a) (j : Nat)
    (regs : RegsPreserved [.x6, .x7, .x12] s t)
    (store : ∀ w, t.getMem w = if w = 4096 then header j else s.getMem w) :
    Ready t p ∧ hashInput t = repeatQ j a ∧ Frame s t := by
  have guard : Ready t p := by
    refine ⟨(regs _ (by decide)).trans old.mode, (regs _ (by decide)).trans old.src,
      (regs _ (by decide)).trans old.bytes, (regs _ (by decide)).trans old.sum,
      (regs _ (by decide)).trans old.five, ?_, ?_, ?_⟩
    all_goals rw [store, if_neg (by decide)]
    exacts [old.z1, old.z6, old.z7]
  refine ⟨guard, ?_, regs.mono (by simp [clobbered]), ?_⟩
  · apply hashInput_eq_mkQuery t 4096 1 le_rfl _ guard.src guard.bytes (by decide) (by decide)
    intro i hi
    rw [store]
    interval_cases i
    · rfl
    all_goals rw [if_neg (by decide)]
    exacts [old.z1, old.w2, old.w3, old.w4, old.w5, old.z6, old.z7]
  · intro w hw
    rw [store, if_neg]
    rintro rfl
    simp at hw

theorem repeat0_call (block : CodeAt im base code) (here : s.pc = base + 104)
    {a : BitVec 256} (old : Reply s p 0x80003200 a) :
    ∃ t, Call im s t p (repeatQ 0 a) (base+116) (header 0) 4112 3 3 := by
  let t := next0.res.st.toState s (base+116)
  have h : t.getReg .x6 = header 0 := by
    simp only [t, SymState.toState_getReg, next0.res, RegFile.get, E.eval, BinOp.eval, old.prev]
    rfl
  obtain ⟨guard, input, frame⟩ := retag (t := t) old 0 (SymState.regsPreserved rfl s _) (by
    intro w
    simp only [t, SymState.toState_getMem, next0.res, memEval, Addr.eval,
      E.eval, BinOp.eval, old.src, old.prev]
    rfl)
  refine ⟨t, guard, ?_, rfl, h, old.dst, ?_, ?_, input, frame⟩
  · have run := symRun_reloc next0 rfl (CodeAt.sub block 26 3 (by decide)) s here (by
      simp [Result.obligs, next0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, old.src]
      decide)
    rw [show next0.res.pc.eval s = 4096#64 + 12#64 by rfl, bv_reloc_pc0, BitVec.add_assoc] at run
    exact run
  · exact (CodeAt.fetch_at block 29 0x73 rfl t rfl).trans decode_ecall
  · exact hashArgumentsValid_of t 4096 4112 1 guard.src guard.bytes old.dst le_rfl
      (by decide) (by decide) (by decide) (by decide)

theorem repeat1_call (block : CodeAt im base code) (here : s.pc = base + 120)
    {a : BitVec 256} (old : Reply s p (header 0) a) :
    ∃ t, Call im s t p (repeatQ 1 a) (base+136) (header 1) 4160 4 4 := by
  let t := next1.res.st.toState s (base+136)
  have h : t.getReg .x6 = header 1 := by
    simp only [t, SymState.toState_getReg, next1.res, RegFile.get, E.eval, BinOp.eval,
      old.prev, old.src]
    rfl
  have dst : t.getReg .x12 = 4160 := by
    simp only [t, SymState.toState_getReg, next1.res, RegFile.get, E.eval, BinOp.eval, old.src]
    rfl
  obtain ⟨guard, input, frame⟩ := retag (t := t) old 1 (SymState.regsPreserved rfl s _) (by
    intro w
    simp only [t, SymState.toState_getMem, next1.res, memEval, Addr.eval,
      E.eval, BinOp.eval, old.src, old.prev]
    rfl)
  refine ⟨t, guard, ?_, rfl, h, dst, ?_, ?_, input, frame⟩
  · have run := symRun_reloc next1 rfl (CodeAt.sub block 30 4 (by decide)) s here (by
      simp [Result.obligs, next1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, old.src]
      decide)
    rw [show next1.res.pc.eval s = 4096#64 + 16#64 by rfl, bv_reloc_pc0, BitVec.add_assoc] at run
    exact run
  · exact (CodeAt.fetch_at block 34 0x73 rfl t rfl).trans decode_ecall
  · exact hashArgumentsValid_of t 4096 4160 1 guard.src guard.bytes dst le_rfl
      (by decide) (by decide) (by decide) (by decide)

/-- Reach the packing continuation for every triple of replies. The
three REMU instructions each cost four cycles. The 32 ordinary instructions
cost 34 + 3 + 4 = 41, leaving 109 of the reference 150 cycles. -/
theorem finalPath {sub : Submission} {budget : Nat}
    (block : CodeAt (sub.image .keygen) base code) (here : s.pc = base)
    (nodes : Nodes s p) (room : 41 ≤ budget)
    (pack : ∀ (t : MachineState) (a : BitVec 256), t.pc = base + 140 → PackInput t p a →
      Frame s t → FinalPath sub t (pure (pkRootOf p a)) 0 (budget-41)) :
    FinalPath sub s (root p) 3 budget := by
  obtain ⟨_, first⟩ := merge_call block here nodes
  refine .hash first.run (by omega) first.op first.mode first.valid first.input rfl ?_
  intro a
  obtain ⟨pc0, reply0, frame0⟩ := first.reply a
  rw [BitVec.add_assoc] at pc0
  obtain ⟨_, second⟩ := repeat0_call block pc0 reply0
  refine .hash second.run (by omega) second.op second.mode second.valid second.input rfl ?_
  intro b
  obtain ⟨pc1, reply1, frame1⟩ := second.reply b
  rw [BitVec.add_assoc] at pc1
  obtain ⟨_, third⟩ := repeat1_call block pc1 reply1
  refine .hash third.run (by omega) third.op third.mode third.valid third.input rfl ?_
  intro z
  obtain ⟨pc2, payload, frame2⟩ := third.pack z
  rw [BitVec.add_assoc] at pc2
  rw [show budget-34-3-4 = budget-41 by omega]
  exact pack _ z pc2 payload (frame0.trans (frame1.trans frame2))

/-- Account for a one-block call, adding its charge to the continuation. -/
private theorem Call.bind {dst : Word} {n : Nat}
    {f : BitVec 256 → OracleComp HashSpec PublicKey}
    {post : MachineState → PublicKey → ExecCost → Prop}
    (call : Call im s t p q pc tag dst k c) (one : q.blocks = 1)
    (next : ∀ a, SimRun im (writeHash t a) (f a) n
      (fun u b d => post u b ((ExecCost.mk (k+1) (c+130) 1 1).add d))) :
    SimRun im s (ShrincsGolfCandidate.S2795.Scheme.hQuery q >>= f) (k+1+n) post := by
  have step := SimRun.steps_then call.run
    (SimRun.of_hash call.op call.mode call.valid call.input)
  refine (SimRun.bind (ideal₂ := f) (m₂ := n)
    (P₂ := fun _ _ _ u b d => post u b ((ExecCost.mk (k+1) (c+130) 1 1).add d)) step ?_).conseq
    le_rfl ?_
  · rintro _ a _ ⟨_, ⟨rfl,rfl⟩, _, rfl⟩ _
    exact next a
  · rintro _ _ _ ⟨_, _, _, _, ⟨_, ⟨rfl,rfl⟩, _, rfl⟩, _, tail, _, rfl⟩ _
    rw [one]
    exact tail

/-- A standalone simulation up to the packing entry, independent of
the calling program. It gives the exact PC and total charge, and a
witness to the digest from which packing must produce the ideal key. -/
theorem run (block : CodeAt im base code) (here : s.pc = base) (nodes : Nodes s p) :
    SimRun im s (root p) 35 (fun t pk cost => t.pc = base + 140 ∧ Frame s t ∧
      cost = ⟨35, 431, 3, 3⟩ ∧ ∃ z, PackInput t p z ∧ pk = pkRootOf p z) := by
  obtain ⟨_, first⟩ := merge_call block here nodes
  refine first.bind (n := 9) rfl ?_
  intro a
  obtain ⟨pc0, reply0, frame0⟩ := first.reply a
  rw [BitVec.add_assoc] at pc0
  obtain ⟨_, second⟩ := repeat0_call block pc0 reply0
  refine second.bind (n := 5) rfl ?_
  intro b
  obtain ⟨pc1, reply1, frame1⟩ := second.reply b
  rw [BitVec.add_assoc] at pc1
  obtain ⟨_, third⟩ := repeat1_call block pc1 reply1
  refine third.bind (n := 0) rfl ?_
  intro z
  obtain ⟨pc2, payload, frame2⟩ := third.pack z
  rw [BitVec.add_assoc] at pc2
  refine (SimRun.of_steps_val (pkRootOf p z) (.refl _)).conseq le_rfl ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  exact ⟨pc2, frame0.trans (frame1.trans frame2), rfl, z, payload, rfl⟩

#print axioms run
#print axioms merge_call
#print axioms repeat0_call
#print axioms repeat1_call
#print axioms Call.reply
#print axioms Call.pack
#print axioms finalPath
end Alias29.U2752.Keygen.RootPackets
