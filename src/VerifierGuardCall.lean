import VerifierForward2752
import EvaluatedHashStep
import ExecutionChargeAlgebra

/-! The first unary call on row 45. The comparison uses the serial
after decrement, so only guard digit 22 selects radix 135 here. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 450000
open OracleComp
attribute [local irreducible] serial item

abbrev decrement.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x28) (.c 0xffffffffffffff00#64))
  ⟨⟨{ RegFile.init with r28 := e0 }, [], []⟩, (.ite .ne e0 (.reg .x24) (.c 0x1b1c#64) (.c 0x1b18#64)), .branch, 2, 2⟩
theorem decrement : (symRun {} (part 108 2) (pc 108) 2) = some decrement.res := by rfl
abbrev special.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 135#64) }, [], []⟩, (.c 0x1b1c#64), .fuel, 1, 1⟩
theorem special : (symRun {} (part 110 1) (pc 110) 1) = some special.res := by rfl
abbrev packet.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x14) (.c 1#64))
  let e1 : E := (.bin .sll (.reg .x15) (.c 63#64))
  let e2 : E := (.bin .or e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl (.reg .x13) (.c 1#64)) (.bin .sll (.reg .x14) (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .sll (.reg .x13) (.c 63#64))), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 8#64⟩, (.reg .x28))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x1b50#64), .ecall, 13, 13⟩
theorem packet : (symRun {} (part 111 14) (pc 111) 14) = some packet.res := by rfl

def firstSerial (s : MachineState) :=
  serial s + ((guardDigit s + 12) <<< (8 : Nat))

def firstRadix (s : MachineState) : Word := if s.getByte 5166 = 22 then 135 else 131

def firstWords (s : MachineState) : Nat → Word
  | 0 => header s
  | 1 => firstSerial s
  | 5 => s.getMem 8192 <<< (63 : Nat)
  | 6 => (s.getMem 8192 >>> (1 : Nat)) ||| (s.getMem 8200 <<< (63 : Nat))
  | 7 => (s.getMem 8200 >>> (1 : Nat)) ||| (s.getMem 8208 <<< (63 : Nat))
  | _ => 0

def firstQuery (s : MachineState) := ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl (firstWords s)

variable {s t u : MachineState}

private theorem lower (b d : Word) :
    b + ((d + 13) <<< (8 : Nat)) + 18446744073709551360#64 =
      b + ((d + 12) <<< (8 : Nat)) := by
  rw [BitVec.shiftLeft_add_distrib, BitVec.shiftLeft_add_distrib,
    BitVec.add_assoc b, BitVec.add_assoc (d <<< (8 : Nat))]
  rfl

private theorem dec_eq (g : Guard s t) :
    t.getReg .x28 + 18446744073709551360#64 = firstSerial s :=
  (congrArg (· + 18446744073709551360#64) g.current).trans
    (lower (serial s) (guardDigit s))

private theorem test (b : Word) (d : BitVec 8) :
    b + ((d.zeroExtend 64 + 12#64) <<< (8 : Nat)) = b + 8704#64 ↔ d = 22#8 := by
  rw [BitVec.add_right_inj]
  simp only [← BitVec.toNat_inj, BitVec.zeroExtend, BitVec.toNat_shiftLeft,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have := d.isLt
  omega

theorem special_iff (s : MachineState) :
    firstSerial s = serial s + 8704 ↔ s.getByte 5166 = 22 :=
  test (serial s) (s.getByte 5166)

private structure Marked (s t u : MachineState) : Prop where
  pc : u.pc = 6940
  tag : u.getReg .x28 = firstSerial s
  radix : u.getReg .x3 = firstRadix s
  regs : RegsPreserved [.x3,.x28] t u
  mem : ∀ a, u.getMem a = t.getMem a

private theorem select (g : Guard s t) :
    ∃ u k, Steps image t k k u ∧ 2 ≤ k ∧ k ≤ 3 ∧ Marked s t u := by
  have h := run 108 2 decrement (by decide) t g.entry trivial
  have p : (decrement.res.toState t).pc =
      if t.getReg .x28 + 18446744073709551360#64 = t.getReg .x24 then
        6936 else 6940 := by
    simp only [Result.toState_pc, decrement.res, E.eval, BinOp.eval, CmpOp.eval,
      bne_iff_ne, ne_eq, ite_not]
    rfl
  rw [dec_eq g, g.limit] at p
  by_cases e : s.getByte 5166 = 22
  · rw [if_pos ((special_iff s).mpr e)] at p
    have q := run 110 1 special (by decide) _ p trivial
    refine ⟨_,3,h.trans q,by decide,le_rfl,rfl,dec_eq g,?_,?_,fun _ => rfl⟩
    · rw [firstRadix,if_pos e]; rfl
    · intro r hr
      cases r <;> first | exact absurd (by decide) hr | rfl
  · rw [if_neg (mt (special_iff s).mp e)] at p
    refine ⟨_,2,h,le_rfl,by decide,p,dec_eq g,?_,SymState.regsPreserved rfl t _,fun _ => rfl⟩
    rw [firstRadix,if_neg e]
    exact g.radix

structure Call (s t u : MachineState) : Prop where
  pc : u.pc = 6992
  op : fetch image u = some (.base .ECALL)
  mode : u.getReg .x5 = 0
  valid : hashArgumentsValid u = true
  query : hashInput u = firstQuery s
  radix : u.getReg .x3 = firstRadix s
  tag : u.getReg .x28 = firstSerial s
  regs : RegsPreserved [.x3,.x6,.x7,.x28] t u
  mem : ∀ p : Word, p.toNat < 4096 ∨ 4160 ≤ p.toNat → u.getMem p = t.getMem p

theorem Guard.call (g : Guard s t) :
    ∃ v k, Steps image t k k v ∧ 15 ≤ k ∧ k ≤ 16 ∧ Call s t v := by
  obtain ⟨u,k,r,lo,hi,m⟩ := select g
  have src := (m.regs .x10 (by decide)).trans g.input
  have len := (m.regs .x11 (by decide)).trans g.len
  have dst := (m.regs .x12 (by decide)).trans g.result
  have ok : packet.res.obligs u := by
    simp only [Result.obligs, packet.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, src]
    decide
  have st := run 111 14 packet (by decide) u m.pc ok
  have op := symRun_ecall packet (atPart 111 14 (by decide)) u ok rfl
  refine ⟨_, k+13, r.trans st, by omega, by omega, rfl, op,
    (m.regs .x5 (by decide)).trans g.mode, ?_, ?_, m.radix, m.tag, ?_, ?_⟩
  · rw [hashArgumentsValid, show (packet.res.toState u).getReg .x10 = 4096 from src,
      show (packet.res.toState u).getReg .x11 = 64 from len,
      show (packet.res.toState u).getReg .x12 = 4160 from dst]
    decide
  · apply hashInput_eq_mkQuery (packet.res.toState u) 4096 1 le_rfl (firstWords s) src len (by decide) (by decide)
    intro j hj
    have a := (m.regs .x13 (by decide)).trans g.lo
    have b := (m.regs .x14 (by decide)).trans g.mid
    have c := (m.regs .x15 (by decide)).trans g.high
    simp only [Result.toState_getMem,packet.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,src,m.tag,a,b,c,m.mem]
    interval_cases j <;> first | rfl | exact g.head | exact g.pad
  · exact m.regs.trans (SymState.regsPreserved (clob := [.x6,.x7]) rfl u _)
      (by simp) (by simp)
  · intro p hp
    rw [← m.mem]
    apply Result.toState_getMem_frame
    simp only [packet.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,src] at hp <;> exact absurd hp (by decide)

theorem Call.answer (g : Guard s t) (c : Call s t u) (a : BitVec 256) :
    (writeHash u a).pc = 6996 ∧
    (∀ j, j < 4 → (writeHash u a).getMem (4160 + BitVec.ofNat 64 (8*j)) =
      a.extractLsb' (64*j) 64) ∧
    (∀ p : Word, p.toNat < 4096 ∨ 4192 ≤ p.toNat →
      (writeHash u a).getMem p = t.getMem p) ∧
    RegsPreserved [.x3,.x6,.x7,.x28] t (writeHash u a) := by
  have dst := (c.regs .x12 (by decide)).trans g.result
  refine ⟨?_,?_,?_,c.regs⟩
  · change u.pc + 4 = _
    rw [c.pc]; rfl
  · intro j hj
    rw [writeHash, dst]
    interval_cases j <;> rfl
  · intro p hp
    rw [writeHash, dst]
    simp only [MachineState.getMem_setPC, MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide))]
    exact c.mem p (by omega)

theorem first_call (hp : s.pc = 6496) :
    ∃ t u k, Guard s t ∧ Call s t u ∧ 933 ≤ k ∧ k ≤ 1026 ∧ Steps image s k k u ∧
      ∀ (h : Hash) (fuel : Nat), evalWithAnswerFn h (Riscv.execute image (fuel+1+k) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel (writeHash u (h (firstQuery s))))).charge
          (k + 130) 1 := by
  obtain ⟨t,i,a,lo,hi,g⟩ := to_guard hp
  obtain ⟨u,j,b,lower,upper,c⟩ := g.call
  refine ⟨t,u,i+j,g,c,by omega,by omega,a.trans b,?_⟩
  intro h fuel
  rw [(a.trans b).execute, evalWithAnswerFn_map,
    evaluated_hash_step h fuel c.op c.mode c.valid, c.query, Execution.charge_charge]
  rfl

#print axioms special_iff
#print axioms Guard.call
#print axioms Call.answer
#print axioms first_call
end Alias29.U2752.Verifier.Forward
