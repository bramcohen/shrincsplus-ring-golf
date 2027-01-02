import VerifierGuardCall

/-! The verifier's owner-chain reply at PC 6996. The arithmetic uses
the radix held across this call and restores 131 for the next call. -/
namespace Alias29.U2752.Verifier.Unary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

variable {s t u : MachineState} {h : Hash} {i j c d n m : Nat}

/-- A segment with an exact instruction count, ordinary cycles and
one-block HASH count. Ordinary cycles exclude the HASH charges. -/
structure Run (h : Hash) (s t : MachineState) (i c n : Nat) : Prop where
  segment : FixedSegment image h (Eq t) s n c
  execute : ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) s) =
    (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (c+130*n) n

theorem Run.steps (h : Hash) (p : Steps image s i c t) : Run h s t i c 0 := by
  refine ⟨.steps p (.next rfl),fun fuel => ?_⟩
  rw [p.execute, evalWithAnswerFn_map, Nat.mul_zero, Nat.add_zero]

theorem Run.hash (h : Hash) (op : fetch image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
    (one : (hashInput s).blocks = 1) :
    Run h s (writeHash s (h (hashInput s))) 1 0 1 := by
  refine ⟨?_,fun fuel => ?_⟩
  · rw [← one, ← Nat.add_zero (hashInput s).blocks]
    exact .hash op mode valid (.next rfl)
  · rw [evaluated_hash_step h fuel op mode valid, one]; rfl

theorem Run.trans (p : Run h s t i c n) (q : Run h t u j d m) :
    Run h s u (i+j) (c+d) (n+m) := by
  refine ⟨p.segment.bind (by rintro _ rfl; exact q.segment),fun fuel => ?_⟩
  rw [show fuel+(i+j) = fuel+j+i by omega,p.execute,q.execute,Execution.charge_charge,
    show c+130*n+(d+130*m) = c+d+130*(n+m) by omega]

structure Node where
  lo : Word
  mid : Word
  high : Word

structure Value (s : MachineState) (x : Node) : Prop where
  lo : s.getReg .x13 = x.lo
  mid : s.getReg .x14 = x.mid
  high : s.getReg .x15 = x.high

def decode (a : BitVec 256) (radix : Word) : Node :=
  let digit := rv64_remu (a.extractLsb' 128 64) radix
  ⟨a.extractLsb' 0 64,
   ((a.extractLsb' 64 64 <<< (7 : Nat)) >>> (7 : Nat)) ||| (digit <<< (57 : Nat)),
   digit >>> (7 : Nat)⟩

structure Ports (s : MachineState) (hd : Word) : Prop where
  mode : s.getReg .x5 = 0
  input : s.getReg .x10 = 4096
  len : s.getReg .x11 = 64
  output : s.getReg .x12 = 4160
  head : s.getMem 4096 = hd
  pad : s.getMem 4112 = 0

abbrev Safe (p : Word) := p.toNat < 4096 ∨ p = 4096 ∨ p = 4112 ∨ 4192 ≤ p.toNat

def scratch := [Reg.x3,.x6,.x7,.x13,.x14,.x15,.x28]

structure Keep (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  mem : ∀ p : Word, Safe p → t.getMem p = s.getMem p

theorem Keep.refl (s : MachineState) : Keep s s := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Keep.trans (a : Keep s t) (b : Keep t u) : Keep s u :=
  ⟨fun r hr => (b.regs r hr).trans (a.regs r hr),
    fun p hp => (b.mem p hp).trans (a.mem p hp)⟩

theorem Keep.ports {hd : Word} (k : Keep s t) (p : Ports s hd) : Ports t hd :=
  ⟨(k.regs _ (by decide)).trans p.mode,(k.regs _ (by decide)).trans p.input,
   (k.regs _ (by decide)).trans p.len,(k.regs _ (by decide)).trans p.output,
   (k.mem _ (by decide)).trans p.head,(k.mem _ (by decide)).trans p.pad⟩

def Words (s : MachineState) (a : BitVec 256) : Prop :=
  ∀ j, j < 4 → s.getMem (4160 + BitVec.ofNat 64 (8*j)) = a.extractLsb' (64*j) 64

theorem written (dst : s.getReg .x12 = 4160) (a : BitVec 256) :
    Words (writeHash s a) a ∧ Keep s (writeHash s a) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro j hj
    rw [writeHash,dst]
    interval_cases j <;> rfl
  · intro p hp
    rw [writeHash,dst]
    simp only [MachineState.getMem_setPC,MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide))]

abbrev loadReply.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x3))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r3 := (.c 131#64), r6 := e2, r7 := e3, r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.ite .ltu (.reg .x29) (.reg .x28) (.c 0x1b10#64) (.c 0x1b80#64)), .branch, 11, 14⟩
theorem loadReply : (symRun {} (part 125 11) (pc 125) 11) = some loadReply.res := by rfl

/-- Consume the three reply words used by the image. The branch is
unsigned and compares the base and the already decremented serial. -/
theorem consume {a : BitVec 256} {radix : Word} (hp : s.pc = 6996)
    (dst : s.getReg .x12 = 4160) (r : s.getReg .x3 = radix) (w : Words s a) :
    ∃ t, Steps image s 11 14 t ∧
      t.pc = (if (s.getReg .x29).ult (s.getReg .x28) then 6928 else 7040) ∧
      Value t (decode a radix) ∧ t.getReg .x3 = 131 ∧ t.getReg .x28 = s.getReg .x28 ∧
      Keep s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have valid : loadReply.res.obligs s := by
    simp only [Result.obligs,loadReply.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst]
    decide
  have st := run 125 11 loadReply (by decide) s hp valid
  have lo : s.getMem (s.getReg .x12) = a.extractLsb' 0 64 := by
    rw [dst]; exact w 0 (by decide)
  have mid : s.getMem (s.getReg .x12 + 8#64) = a.extractLsb' 64 64 := by
    rw [dst]; exact w 1 (by decide)
  have hi : s.getMem (s.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
    rw [dst]; exact w 2 (by decide)
  refine ⟨_,st,rfl,⟨lo,?_,?_⟩,rfl,rfl,⟨SymState.regsPreserved rfl s _,fun _ _ => rfl⟩,fun _ => rfl⟩
  all_goals
    simp only [Result.toState_getReg,loadReply.res,RegFile.get,E.eval,BinOp.eval,mid,hi,r]
    rfl

#print axioms Run.trans
#print axioms consume
end Alias29.U2752.Verifier.Unary
