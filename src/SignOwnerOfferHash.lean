import SignOwnerOfferCall
import EvaluatedHashStep
import IssuedPaths

/-! From the owner's offer instruction through the first HT0 HASH.
All eight query words are specified in the pre-offer state. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Issued
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def packetCode : List (BitVec 32) :=
  [0x00004537, 0x81813303, 0x00c31313, 0x00436313, 0x00653023, 0x81013303,
   0x00935313, 0x00653423, 0x00c53823, 0x00d53c23, 0x02f53023, 0x03053423,
   0x02053823, 0x02053c23, 0x00000293, 0x04000593, 0x04050613, 0x00000073]

private theorem packet_at : CodeAt image 0x20ec packetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev pack.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl e1 (.c 9#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e2, r10 := (.c 0x4000#64), r11 := (.c 64#64), r12 := (.c 0x4040#64) }, [(⟨none, 0x4038#64⟩, (.c 0#64)), (⟨none, 0x4030#64⟩, (.c 0#64)), (⟨none, 0x4028#64⟩, (.reg .x16)), (⟨none, 0x4020#64⟩, (.reg .x15)), (⟨none, 0x4018#64⟩, (.reg .x13)), (⟨none, 0x4010#64⟩, (.reg .x12)), (⟨none, 0x4008#64⟩, e2), (⟨none, 0x4000#64⟩, (.bin .or (.bin .sll (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff818#64))) (.c 12#64)) (.c 4#64)))], [.ne ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ ⟨none, 0x4000#64⟩, .valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff818#64⟩ 8]⟩, (.c 0x2130#64), .ecall, 17, 17⟩
theorem pack : (symRun {noAlias := true} packetCode 0x20ec#64 18) = some pack.res := by rfl

def words (s : MachineState) : Nat → Word
  | 0 => (s.getMem 4328 <<< (12 : Nat)) ||| 4
  | 1 => s.getMem 4320 >>> (9 : Nat)
  | 2 => s.getMem (s.getReg .x17)
  | 3 => s.getMem (s.getReg .x17 + 8)
  | 4 => s.getMem (s.getReg .x18)
  | 5 => s.getMem (s.getReg .x18 + 8)
  | _ => 0

def query (s : MachineState) : Query :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 (by decide) (words s)

def packet (t : MachineState) := pack.res.toState t
def answer (t : MachineState) (a : BitVec 256) := writeHash (packet t) a

variable {h : Tree} {s t : MachineState}

theorem Called.packet_run (call : Called h s t) (base : s.getReg .x2 = 0x18d0) :
    Steps image t 17 17 (packet t) ∧ QueryAt image (query s) (packet t) := by
  have state := call.state.trans base
  have ok : pack.res.obligs t := by
    simp only [Result.obligs,pack.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,state]
    decide
  refine ⟨symRun_sound pack packet_at t call.pc ok,
    ⟨symRun_ecall pack packet_at t ok rfl,rfl,?_,?_⟩⟩
  · exact hashArgumentsValid_of _ 0x4000 0x4040 1 rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine hashInput_eq_mkQuery _ 0x4000 1 (by decide) (words s) rfl rfl (by decide) (by decide) ?_
    intro j hj
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · change (t.getMem (t.getReg .x2 + 18446744073709549592#64) <<< (12 : Nat)) ||| 4 = _
      rw [state]
      exact congrArg (fun x : Word => (x <<< (12 : Nat)) ||| 4)
        (call.frame 4328 (by unfold Outside; decide))
    · change (t.getMem (t.getReg .x2 + 18446744073709549584#64) >>> (9 : Nat)) = _
      rw [state]
      exact congrArg (fun x : Word => x >>> (9 : Nat)) (call.frame 4320 (by unfold Outside; decide))
    · exact call.inputs.1
    · exact call.inputs.2.1
    · exact call.inputs.2.2.1
    · exact call.inputs.2.2.2
    · rfl
    · rfl

private theorem answer_frame (t : MachineState) (a : BitVec 256) (p : Word)
    (away : p.toNat < 0x4000 ∨ 0x4060 ≤ p.toNat) :
    (answer t a).getMem p = t.getMem p := by
  rw [answer,writeHash,show (packet t).getReg .x12 = 0x4040 by rfl]
  simp only [MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide))]
  apply Result.toState_getMem_frame
  simp only [pack.res,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp only [Addr.eval] <;> rintro rfl <;> exact absurd away (by decide)

structure Answered (h : Tree) (s u : MachineState) (a : BitVec 256) : Prop where
  pc : u.pc = 0x2134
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

theorem Called.answered (call : Called h s t) (a : BitVec 256) : Answered h s (answer t a) a := by
  refine ⟨rfl,call.link,call.state,rfl,?_,?_,?_,fun p hp away =>
    (answer_frame t a p away).trans (call.frame p hp)⟩
  · intro j hj
    obtain rfl|rfl|rfl|rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals rfl
  · rw [← call.spill]
    unfold saved
    repeat' rw [answer_frame t a _ (by decide)]
  · rw [← call.debit]
    change extractWord32 ((answer t a).getMem 0x100010) 0 = _
    rw [answer_frame t a _ (by decide)]
    rfl

/-- For any fixed oracle, 39 ordinary instructions precede the ECALL.
The interpreter takes 40 fuel and charges 169 cycles and one block. -/
theorem through_hash (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0x100000)
    (base : s.getReg .x2 = 0x18d0) (more : count s ≠ 0) (valid : Pair (regs s))
    (hash : Hash) :
    ∃ u, Answered h s u (hash (query s)) ∧ ∀ fuel,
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
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer
