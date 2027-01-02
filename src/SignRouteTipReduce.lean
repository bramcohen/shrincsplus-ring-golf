import SignRouteTipExtra
import LowerLeafExactRing

/-! End of both lower tip paths, from the HASH reply to the first
load of the list end. HT0 keeps 56 bits from the middle limb, HT1
and HT2 keep 55. All levels use radix 131. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open LowerFrames (tipPC choose w seekPC First)
open Issued (QueryAt)
open RingRows (Run)
open LowerLeaf (Exact)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2100000

variable {l : Layer} {s t u : MachineState} {a : BitVec 256} {h : Hash}

def finalPC (l : Layer) := tipPC l + choose l 124 188 188
def reducePC (l : Layer) := TopSeek.loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)) + 60
def bits (l : Layer) : Nat := choose l 56 55 55
def blocks (l : Layer) : Nat := choose l 1 2 2

def tailCode (l : Layer) : List (BitVec 32) :=
  [0x00000913,choose l 0x03800993 0x03700993 0x03700993,0x0400006f]

def reduceCode : List (BitVec 32) :=
  [0x00063683,0x00863703,0x01063783,0x03b7f7b3,0x013797b3,
   0x04000813,0x41380833,0x01071733,0x01075733,0x00e7e7b3]

private theorem tail_at (l : Layer) : CodeAt image (finalPC l) (tailCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem reduce_at (l : Layer) : CodeAt image (reducePC l) reduceCode := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev short.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r18 := (.c 0#64), r19 := (.c 56#64) }, [], []⟩, (.c 0x3b1c#64), .jump, 3, 3⟩
theorem short : (symRun {} (tailCode .ht0) (finalPC .ht0) 3) = some short.res := by rfl
abbrev long.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r18 := (.c 0#64), r19 := (.c 55#64) }, [], []⟩, (.c 0x4630#64), .jump, 3, 3⟩
theorem long : (symRun {} (tailCode .ht1) (finalPC .ht1) 3) = some long.res := by rfl
abbrev reduce.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sub (.c 64#64) (.reg .x19))
  let e3 : E := (.bin .sll e1 e2)
  let e4 : E := (.bin .srl e3 e2)
  ⟨⟨{ RegFile.init with r13 := (.ld (.reg .x12)), r14 := e4, r15 := (.bin .or (.bin .sll (.bin .remu (.ld (.bin .add (.reg .x12) (.c 16#64))) (.reg .x27)) (.reg .x19)) e4), r16 := e2 }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x1028#64), .fuel, 10, 13⟩
theorem reduce : (symRun {} reduceCode 0x1000 10) = some reduce.res := by rfl

def tail (l : Layer) :=
  { (choose l short.res long.res long.res) with pc := .c (reducePC l) }

private theorem tail_exec (l : Layer) :
    symRun {} (tailCode l) (finalPC l) 3 = some (tail l) := by
  cases l <;> rfl

def middle (l : Layer) (a : BitVec 256) :=
  (a.extractLsb' 64 64 <<< (64-bits l)) >>> (64-bits l)

def high (l : Layer) (a : BitVec 256) :=
  (rv64_remu (a.extractLsb' 128 64) 131 <<< bits l) ||| middle l a

structure Parsed (l : Layer) (s : MachineState) (a : BitVec 256) : Prop extends Answer s a where
  pc : s.pc = reducePC l + 40
  lo : s.getReg .x13 = a.extractLsb' 0 64
  mid : s.getReg .x14 = middle l a
  hi : s.getReg .x15 = high l a
  right : s.getReg .x18 = 0
  width : s.getReg .x19 = w (bits l)

private theorem tail_run (pc : s.pc = finalPC l) (ans : Answer s a) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = reducePC l ∧ Answer t a ∧ Frame s t ∧
      t.getReg .x18 = 0 ∧ t.getReg .x19 = w (bits l) := by
  have ok : (tail l).obligs s := by cases l <;> trivial
  have step : Steps image s 3 3 ((tail l).toState s) := by
    have run := symRun_sound (tail_exec l) (tail_at l) s pc ok
    cases l <;> exact run
  refine ⟨_,step,rfl,?_,⟨SymState.regsPreserved (st := (tail l).st) (by cases l <;> rfl) s _,
    ?_,?_⟩,?_,?_⟩
  · cases l <;> exact ⟨ans.mode,ans.src,ans.len,ans.dst,ans.radix,ans.words⟩
  · intro x _
    cases l <;> rfl
  all_goals cases l <;> rfl

def endState (l : Layer) (s : MachineState) := reduce.res.st.toState s (reducePC l + 40)

theorem parse (pc : s.pc = finalPC l) (ans : Answer s a) :
    ∃ t, Steps image s 13 16 t ∧ Parsed l t a ∧ Frame s t := by
  obtain ⟨u,st,here,r,f,z,amount⟩ := tail_run pc ans
  have ok : reduce.res.obligs u := by
    simp only [Result.obligs,reduce.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dst]
    decide
  have step := symRun_reloc reduce rfl (reduce_at l) u here ok
  have eq : reduce.res.pc.eval u + (reducePC l - 0x1000#64) = reducePC l + 40 := by
    cases l <;> rfl
  rw [eq] at step
  have w0 : u.getMem (u.getReg .x12) = a.extractLsb' 0 64 := by
    rw [r.dst]; exact r.words 0 (by decide)
  have w1 : u.getMem (u.getReg .x12 + 8#64) = a.extractLsb' 64 64 := by
    rw [r.dst]; exact r.words 1 (by decide)
  have w2 : u.getMem (u.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
    rw [r.dst]; exact r.words 2 (by decide)
  have shift : (64#64 - u.getReg .x19).toNat % 64 = 64 - bits l := by
    rw [amount]; cases l <;> rfl
  have off : (u.getReg .x19).toNat % 64 = bits l := by
    rw [amount]; cases l <;> rfl
  refine ⟨endState l u,st.trans step,⟨⟨r.mode,r.src,r.len,r.dst,r.radix,r.words⟩,
    rfl,w0,?_,?_,z,amount⟩, f.trans ⟨SymState.regsPreserved (st:=reduce.res.st) rfl u _,
      fun _ _ => rfl,rfl⟩⟩
  · simp only [endState,SymState.toState_getReg,reduce.res,RegFile.get,E.eval,BinOp.eval,w1,shift]
    rfl
  · simp only [endState,SymState.toState_getReg,reduce.res,RegFile.get,E.eval,BinOp.eval,
      w1,w2,shift,r.radix,off]
    rfl

/-- The reply used by reduce. The second query repeats the index
and clears the high 24 bits from the first header before adding 2048. -/
def reply (l : Layer) (h : Hash) (header index : Word) (a : BitVec 256) :=
  match l with
  | .ht0 => a
  | _ => h (query header index a)

/-- After the first reply HT0 only parses it. Both other layers
prepare a second packet in 15 steps, call HASH and then parse. -/
def replySteps (l : Layer) : Nat := choose l 13 29 29
def replyCycles (l : Layer) : Nat := choose l 16 161 161

def drawSteps (l : Layer) := 30 + (1 + replySteps l)
def drawCycles (l : Layer) := 30 + (130 + replyCycles l)

theorem finish_exact (h : Hash) (pc : s.pc = tipPC l + 124) (ans : Answer s a) :
    ∃ t, Exact h s t (replySteps l) (replyCycles l) (blocks l - 1) ∧
      Parsed l t (reply l h (s.getReg .x9) (s.getMem 0x2008) a) ∧ Frame s t := by
  rcases Classical.em (l = .ht0) with rfl|more
  · obtain ⟨t,steps,out,frame⟩ := parse (l:=.ht0) pc ans
    exact ⟨t,.steps steps,out,frame⟩
  obtain ⟨steps,op⟩ := second more pc ans
  let b := h (query (s.getReg .x9) (s.getMem 0x2008) a)
  obtain ⟨answer,frame⟩ := second_reply l ans b
  have ask : Exact h (packet l s) (writeHash (packet l s) b) 1 130 1 := by
    unfold b
    rw [← op.input]
    exact .hash op.op op.mode op.valid (by rw [op.input]; rfl)
  have pos : (writeHash (packet l s) b).pc = finalPC l := by
    cases l <;> first | rfl | exact (more rfl).elim
  obtain ⟨t,done,out,w⟩ := parse pos answer
  refine ⟨t,?_,?_,frame.trans w⟩
  · exact ((Exact.steps steps).trans (ask.trans (.steps done))).price_eq
      (by cases l <;> first | rfl | exact (more rfl).elim)
      (by cases l <;> first | rfl | exact (more rfl).elim)
      (by cases l <;> first | rfl | exact (more rfl).elim)
  · cases l <;> first | exact out | exact (more rfl).elim

theorem finish (h : Hash) (pc : s.pc = tipPC l + 124) (ans : Answer s a) :
    ∃ t, Run h s t (blocks l - 1) ∧
      Parsed l t (reply l h (s.getReg .x9) (s.getMem 0x2008) a) ∧ Frame s t := by
  obtain ⟨t,path,out,frame⟩ := finish_exact h pc ans
  exact ⟨t,path.ring,out,frame⟩

#print axioms parse
#print axioms finish_exact
#print axioms finish
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
