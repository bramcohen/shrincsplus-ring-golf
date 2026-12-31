import Alias29PkQueries
import Alias29StartBase
import Keygen2752
namespace Alias29.U2752.Keygen.RootPackets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk
set_option autoImplicit false
set_option maxRecDepth 6400
def code : List (BitVec 32) := [
 0x00001537,
 0x04000593,
 0x00000293,
 0x40002337,
 0x90030313,
 0x00131313,
 0x00653023,
 0x00053423,
 0x00c53823,
 0x00d53c23,
 0x02f53023,
 0x03053423,
 0x02053823,
 0x02053c23,
 0x00500a93,
 0x01365a13,
 0x0137d393,
 0x007a0a33,
 0x0356f3b3,
 0x03587633,
 0x00c383b3,
 0x00139393,
 0x007a0a33,
 0x035a7a33,
 0x01050613,
 0x00000073,
 0x40030313,
 0x40030313,
 0x00653023,
 0x00000073,
 0x01551393,
 0x00730333,
 0x00653023,
 0x04050613,
 0x00000073]
shrincs_block init := symRun {} (code.take 25) 4096#64 25
shrincs_block next0 := symRun {} ((code.drop 26).take 3) 4096#64 3
shrincs_block next1 := symRun {} ((code.drop 30).take 4) 4096#64 4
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
structure Ready (s : MachineState) (p : Pair) : Prop where
 mode : s.getReg .x5 = 0
 src : s.getReg .x10 = 4096
 bytes : s.getReg .x11 = 64
 sum : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2)
 five : s.getReg .x21 = 5
 z1 : s.getMem 4104 = 0
 z6 : s.getMem 4144 = 0
 z7 : s.getMem 4152 = 0
structure Reply (s : MachineState) (p : Pair) (tag : Word) (a : BitVec 256) : Prop
  extends Ready s p where
 prev : s.getReg .x6 = tag
 dst : s.getReg .x12 = 4112
 w2 : s.getMem 4112 = a.extractLsb' 0 64
 w3 : s.getMem 4120 = a.extractLsb' 64 64
 w4 : s.getMem 4128 = a.extractLsb' 128 64
 w5 : s.getMem 4136 = a.extractLsb' 192 64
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
#print axioms merge_call
#print axioms repeat0_call
#print axioms repeat1_call
#print axioms Call.reply
#print axioms Call.pack
end Alias29.U2752.Keygen.RootPackets
