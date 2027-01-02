import SignGateCode

/-! The signer's scan reads the counter from x25, overwrites the two
salt words and sends the tag-3 packet. The hash and message are fixed
throughout. Parse the digest and retain the seed and loop registers. -/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.Contest.SaltWire.Machine.Example (scanCode)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

/-- After a paid retry the image reloads the saved counter. On a skip
the live counter is x25 alone. -/
structure Ready (entry : MachineState) (h : Hash) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1238
  header : Header entry s 3
  lo : s.getReg .x8 = (h (seed entry)).extractLsb' 0 64
  hi : s.getReg .x9 = ((h (seed entry)).extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  ix : s.getReg .x25 = BitVec.ofNat 64 i
  limit : s.getReg .x26 = 2^25

def copied (s : MachineState) := execInstrBr s (.ADDI .x18 .x25 0)
abbrev prepare.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.reg .x18))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨none, 0x1010#64⟩, (.bin .srl (.bin .sll (.bin .add (.reg .x9) (.bin .sltu e0 (.reg .x8))) (.c 36#64)) (.c 36#64))), (⟨none, 0x1008#64⟩, e0)], []⟩, (.c 0x1268#64), .ecall, 11, 11⟩
theorem prepare : (symRun {} scanCode 0x123c 12) = some prepare.res := by rfl
def atHash (s : MachineState) := prepare.res.toState (copied s)
def reply (s : MachineState) (a : BitVec 256) := writeHash (atHash s) a

/-- This includes the state base, indexing constants and both marks.
All memory outside the salt and the four reply words survives. -/
def saved : List Reg :=
  [.x2,.x3,.x4,.x8,.x9,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

def Outside (p : Word) :=
  p ≠ 4104 ∧ p ≠ 4112 ∧ (p.toNat < 4160 ∨ 4192 ≤ p.toNat)

structure Frame (s t : MachineState) : Prop where
  regs : ∀ r ∈ saved, t.getReg r = s.getReg r
  mem : ∀ p, Outside p → t.getMem p = s.getMem p

variable {s t entry : MachineState} {i : Nat} {h : Hash}

theorem Ready.call (ready : Ready entry h i s) :
    Call image s (atHash s) 12 12 (Alias29.Contest.SaltWire.index entry h i) := by
  have first : fetch image s = some (.base (.ADDI .x18 .x25 0)) :=
    (CodeAt.fetch_at copy_at 0 _ rfl s ready.pc).trans rfl
  have pc : (copied s).pc = 0x123c := congrArg (· + 4) ready.pc
  have count : Counter (copied s) (h (seed entry)) i := by
    refine ⟨ready.lo, ready.hi, ?_⟩
    change s.getReg .x25 + 0#64 = _
    rw [BitVec.add_zero, ready.ix]
  have words : Packet entry (atHash s) 3 (low (copied s)) (high (copied s)) :=
    ⟨⟨ready.header.first, ready.header.m0, ready.header.m1, ready.header.m2,
      ready.header.m3, ready.header.pad⟩, rfl, rfl⟩
  have run := scan_call (symRun_sound prepare salt_at (copied s) pc True.intro)
    ⟨symRun_ecall prepare salt_at (copied s) True.intro rfl, rfl, rfl, rfl, rfl⟩ count words
  exact ⟨.step first rfl run.prep, run.atHash, run.one, run.dst⟩

theorem reply_frame (s : MachineState) (a : BitVec 256) : Frame s (reply s a) := by
  constructor
  · intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)
  · intro p hp
    obtain ⟨h₁,h₂,ho⟩ := hp
    rw [reply, writeHash, show (atHash s).getReg .x12 = 4160 by rfl]
    simp only [MachineState.getMem_setPC, MachineState.writeWords]
    rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ho (by decide)),
      MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ho (by decide)),
      MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ho (by decide)),
      MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ho (by decide))]
    change (atHash s).getMem p = (copied s).getMem p
    apply memEval_frame
    simp only [prepare.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl)
    · exact h₂
    · exact h₁

def parsed (s : MachineState) (a : BitVec 256) := DigestGate.finish (reply s a)

/-- The 36 ordinary instructions after the hash need 54 cycles. -/
theorem Ready.parse (ready : Ready entry h i s) (a : BitVec 256) :
    Steps image (reply s a) 36 54 (parsed s a) ∧
    (parsed s a).pc = 0x12fc ∧ DigestGate.Parsed a (parsed s a) ∧
    Frame s (parsed s a) := by
  have pc : (reply s a).pc = 0x126c := rfl
  have atGate : CodeAt image (reply s a).pc DigestGate.block := by rw [pc]; exact gate_at
  have data : readBuffer (reply s a) 4160 32 = a :=
    (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mpr (ready.call.answer a)
  obtain ⟨run,_,out,_,regs,mem⟩ := DigestGate.full atGate rfl data
  have kept := reply_frame s a
  refine ⟨run, rfl, out, ⟨?_, fun p hp => (mem p).trans (kept.mem p hp)⟩⟩
  intro r hr
  apply (regs r ?_).trans (kept.regs r hr)
  cases r <;> first | decide | exact absurd hr (by decide)

/-- Execute the actual image from the top of the scan. The result is
independent of how much fuel the interpreter gives the suffix. -/
theorem Ready.execute (ready : Ready entry h i s) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel + 49) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel
        (parsed s (h (Alias29.Contest.SaltWire.index entry h i))))).charge 196 1 := by
  have run := ready.call.execute h (fuel + 36)
  change evalWithAnswerFn h _ =
    (evalWithAnswerFn h (Riscv.execute image (fuel + 36)
      (reply s (h (Alias29.Contest.SaltWire.index entry h i))))).charge _ _ at run
  rw [(ready.parse _).1.execute fuel, evalWithAnswerFn_map, charge_charge] at run
  exact run

#print axioms prepare
#print axioms Ready.call
#print axioms reply_frame
#print axioms Ready.parse
#print axioms Ready.execute
end Alias29.U2752.Signer.Scan
