import SignUpperOfferCall
import EvaluatedHashStep
import IssuedPaths

/-! From a lower tree offer through the first HASH of the next level.
All eight query words are specified in the pre-offer state. -/
namespace Alias29.U2752.Signer.Scan.Stores.UpperOffer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Issued
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def packetCode (h : Tree) : List (BitVec 32) :=
  [0x00004537,
   (match h with | .one => 0x82013303 | .two => 0x82813303 | .three => 0x83013303),
   0x00c31313,
   (match h with | .one => 0x10436313 | .two => 0x20436313 | .three => 0x30436313),
   0x00653023, 0x81013303,
   (match h with | .one => 0x01335313 | .two => 0x01c35313 | .three => 0x02535313),
   0x00653423, 0x00c53823, 0x00d53c23, 0x02f53023, 0x03053423,
   0x02053823, 0x02053c23, 0x00000293, 0x04000593, 0x04050613, 0x00000073]

private theorem packet_at (h : Tree) : CodeAt image h.callback (packetCode h) := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev pack1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl e1 (.c 19#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e2, r10 := (.c 0x4000#64), r11 := (.c 64#64), r12 := (.c 0x4040#64) }, [(⟨none, 0x4038#64⟩, (.c 0#64)), (⟨none, 0x4030#64⟩, (.c 0#64)), (⟨none, 0x4028#64⟩, (.reg .x16)), (⟨none, 0x4020#64⟩, (.reg .x15)), (⟨none, 0x4018#64⟩, (.reg .x13)), (⟨none, 0x4010#64⟩, (.reg .x12)), (⟨none, 0x4008#64⟩, e2), (⟨none, 0x4000#64⟩, (.bin .or (.bin .sll (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff820#64))) (.c 12#64)) (.c 0x104#64)))], [.ne ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ ⟨none, 0x4000#64⟩, .valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff820#64⟩ 8]⟩, (.c 0x268c#64), .ecall, 17, 17⟩
theorem pack1 : (symRun {noAlias := true} (packetCode .one) 0x2648#64 18) = some pack1.res := by rfl
abbrev pack2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl e1 (.c 28#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e2, r10 := (.c 0x4000#64), r11 := (.c 64#64), r12 := (.c 0x4040#64) }, [(⟨none, 0x4038#64⟩, (.c 0#64)), (⟨none, 0x4030#64⟩, (.c 0#64)), (⟨none, 0x4028#64⟩, (.reg .x16)), (⟨none, 0x4020#64⟩, (.reg .x15)), (⟨none, 0x4018#64⟩, (.reg .x13)), (⟨none, 0x4010#64⟩, (.reg .x12)), (⟨none, 0x4008#64⟩, e2), (⟨none, 0x4000#64⟩, (.bin .or (.bin .sll (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff828#64))) (.c 12#64)) (.c 0x204#64)))], [.ne ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ ⟨none, 0x4000#64⟩, .valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff828#64⟩ 8]⟩, (.c 0x2c54#64), .ecall, 17, 17⟩
theorem pack2 : (symRun {noAlias := true} (packetCode .two) 0x2c10#64 18) = some pack2.res := by rfl
abbrev pack3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl e1 (.c 37#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e2, r10 := (.c 0x4000#64), r11 := (.c 64#64), r12 := (.c 0x4040#64) }, [(⟨none, 0x4038#64⟩, (.c 0#64)), (⟨none, 0x4030#64⟩, (.c 0#64)), (⟨none, 0x4028#64⟩, (.reg .x16)), (⟨none, 0x4020#64⟩, (.reg .x15)), (⟨none, 0x4018#64⟩, (.reg .x13)), (⟨none, 0x4010#64⟩, (.reg .x12)), (⟨none, 0x4008#64⟩, e2), (⟨none, 0x4000#64⟩, (.bin .or (.bin .sll (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff830#64))) (.c 12#64)) (.c 0x304#64)))], [.ne ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ ⟨none, 0x4000#64⟩, .valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff830#64⟩ 8]⟩, (.c 0x31b0#64), .ecall, 17, 17⟩
theorem pack3 : (symRun {noAlias := true} (packetCode .three) 0x316c#64 18) = some pack3.res := by rfl

def packed : Tree → Result
  | .one => pack1.res | .two => pack2.res | .three => pack3.res

def Tree.offset (h : Tree) := BitVec.ofNat 64 (4328 + 8 * h.idx)
def Tree.tag (h : Tree) := BitVec.ofNat 64 (4 + 256 * h.idx)
def Tree.shift : Tree → Nat
  | .one => 19 | .two => 28 | .three => 37

def words (h : Tree) (s : MachineState) : Nat → Word
  | 0 => (s.getMem h.offset <<< (12 : Nat)) ||| h.tag
  | 1 => s.getMem 4320 >>> h.shift
  | 2 => s.getMem (s.getReg .x17)
  | 3 => s.getMem (s.getReg .x17 + 8)
  | 4 => s.getMem (s.getReg .x18)
  | 5 => s.getMem (s.getReg .x18 + 8)
  | _ => 0

def query (h : Tree) (s : MachineState) : Query :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 (by decide) (words h s)

def packet (h : Tree) (t : MachineState) := (packed h).toState t
def answer (h : Tree) (t : MachineState) (a : BitVec 256) := writeHash (packet h t) a

variable {h : Tree} {s t : MachineState}

theorem Called.packet_run (call : Called h s t) (base : s.getReg .x2 = 0x18d0) :
    Steps image t 17 17 (packet h t) ∧ QueryAt image (query h s) (packet h t) := by
  have state := call.state.trans base
  have ok : (packed h).obligs t := by
    cases h <;>
      simp only [Result.obligs,packed,pack1.res,pack2.res,pack3.res,Oblig.all,
        Oblig.holds,Addr.eval,E.eval,state] <;> decide
  have exec : Steps image t 17 17 (packet h t) ∧
      fetch image (packet h t) = some (.base .ECALL) := by
    have code := packet_at h
    cases h
    · exact ⟨symRun_sound pack1 code t call.pc ok,symRun_ecall pack1 code t ok rfl⟩
    · exact ⟨symRun_sound pack2 code t call.pc ok,symRun_ecall pack2 code t ok rfl⟩
    · exact ⟨symRun_sound pack3 code t call.pc ok,symRun_ecall pack3 code t ok rfl⟩
  have src : (packet h t).getReg .x10 = 0x4000 := by cases h <;> rfl
  have len : (packet h t).getReg .x11 = 64 := by cases h <;> rfl
  refine ⟨exec.1,⟨exec.2,by cases h <;> rfl,?_,?_⟩⟩
  · exact hashArgumentsValid_of _ 0x4000 0x4040 1 src len (by cases h <;> rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine hashInput_eq_mkQuery _ 0x4000 1 (by decide) (words h s) src len (by decide) (by decide) ?_
    intro j hj
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · have read : (packet h t).getMem 0x4000 =
          (t.getMem (t.getReg .x2 + (h.offset - 0x18d0)) <<< (12 : Nat)) ||| h.tag := by
        cases h <;> rfl
      rw [state,show (0x18d0 : Word) + (h.offset - 0x18d0) = h.offset by cases h <;> rfl,
        call.frame _ (by cases h <;> unfold Outside <;> decide)] at read
      exact read
    · have read : (packet h t).getMem 0x4008 =
          t.getMem (t.getReg .x2 + 18446744073709549584#64) >>> h.shift := by
        cases h <;> rfl
      rw [state] at read
      exact read.trans (congrArg (fun x : Word => x >>> h.shift)
        (call.frame 4320 (by unfold Outside; decide)))
    · cases h <;> exact call.inputs.1
    · cases h <;> exact call.inputs.2.1
    · cases h <;> exact call.inputs.2.2.1
    · cases h <;> exact call.inputs.2.2.2
    · cases h <;> rfl
    · cases h <;> rfl

private theorem packet_frame (h : Tree) (t : MachineState) (p : Word)
    (away : p.toNat < 0x4000 ∨ 0x4060 ≤ p.toNat) :
    (packet h t).getMem p = t.getMem p := by
  apply Result.toState_getMem_frame
  cases h <;> simp only [packed,pack1.res,pack2.res,pack3.res,List.mem_cons,List.not_mem_nil,or_false] <;>
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp only [Addr.eval] <;> rintro rfl <;> exact absurd away (by decide)

theorem count_packet (h : Tree) (t : MachineState) :
    count (packet h t) = count t := by
  change extractWord32 ((packet h t).getMem 0xb2010) 0 =
    extractWord32 (t.getMem 0xb2010) 0
  rw [packet_frame h t _ (by decide)]

private theorem answer_frame (h : Tree) (t : MachineState) (a : BitVec 256) (p : Word)
    (away : p.toNat < 0x4000 ∨ 0x4060 ≤ p.toNat) :
    (answer h t a).getMem p = t.getMem p := by
  rw [answer,writeHash,show (packet h t).getReg .x12 = 0x4040 by cases h <;> rfl]
  simp only [MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide))]
  exact packet_frame h t p away

structure Answered (h : Tree) (s u : MachineState) (a : BitVec 256) : Prop where
  pc : u.pc = h.entry
  link : u.getReg .x1 = h.pc 22
  state : u.getReg .x2 = s.getReg .x2
  dst : u.getReg .x12 = 0x4040
  reply : ∀ j, j < 4 → u.getMem (atByte (0x4040 + 8*j)) = a.extractLsb' (64*j) 64
  spill : saved u = regs s
  debit : count u = count s - 1
  frame : ∀ p, Outside p → p.toNat < 0x4000 ∨ 0x4060 ≤ p.toNat → u.getMem p = s.getMem p

theorem Answered.keeps {u : MachineState} {a : BitVec 256} (out : Answered h s u a) :
    Keeps s u := by
  intro p hp
  have := hp.bounds
  apply out.frame
  · unfold Outside; omega
  · omega

theorem Called.answered (call : Called h s t) (a : BitVec 256) : Answered h s (answer h t a) a := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun p hp away =>
    (answer_frame h t a p away).trans (call.frame p hp)⟩
  · cases h <;> rfl
  · cases h <;> exact call.link
  · cases h <;> exact call.state
  · cases h <;> rfl
  · intro j hj
    obtain rfl|rfl|rfl|rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals cases h <;> rfl
  · rw [← call.spill]
    unfold saved
    repeat' rw [answer_frame h t a _ (by decide)]
  · rw [← call.debit]
    change extractWord32 ((answer h t a).getMem 0xb2010) 0 = _
    rw [answer_frame h t a _ (by decide)]
    rfl

/-- For any fixed oracle, 39 ordinary instructions precede the ECALL.
The interpreter takes 40 fuel and charges 169 cycles and one block. -/
theorem through_hash (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0xb2000)
    (base : s.getReg .x2 = 0x18d0) (more : count s ≠ 0) (valid : Pair (regs s))
    (hash : Hash) :
    ∃ u, Answered h s u (hash (query h s)) ∧ ∀ fuel,
      evalWithAnswerFn hash (Riscv.execute image (fuel + 40) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel u)).charge 169 1 := by
  obtain ⟨t,r,call⟩ := submit pc ctrl more valid
  obtain ⟨q,op⟩ := call.packet_run base
  refine ⟨_,call.answered _,?_⟩
  intro fuel
  rw [show fuel + 40 = fuel + 1 + (22+17) from rfl, (r.trans q).execute,evalWithAnswerFn_map,
    evaluated_hash_step hash fuel op.op op.mode op.valid,op.input,charge_charge]
  rfl

#print axioms through_hash
end Alias29.U2752.Signer.Scan.Stores.UpperOffer
