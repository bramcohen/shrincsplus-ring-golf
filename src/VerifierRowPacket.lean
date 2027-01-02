import VerifierRowSetup
import EvaluatedHashStep
import ExecutionChargeAlgebra

/-! A single sibling HASH request at PC 7156. Each request uses the
serial after decrement, without the guard's exceptional radix. -/
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

structure Ports (s : MachineState) : Prop where
  radix : s.getReg .x3 = 131
  mode : s.getReg .x5 = 0
  source : s.getReg .x10 = 4096
  count : s.getReg .x11 = 64
  dest : s.getReg .x12 = 4160
  pad : s.getMem 4112 = 0

abbrev Safe (p : Word) := p.toNat < 4096 ∨ p = 4096 ∨ p = 4112 ∨ 4192 ≤ p.toNat
def work := [Reg.x6,.x7,.x13,.x14,.x15,.x28]

structure Kept (s t : MachineState) : Prop where
  regs : RegsPreserved work s t
  mem : ∀ p, Safe p → t.getMem p = s.getMem p

variable {s t u : MachineState} {i n : Nat} {w : Word}

theorem Kept.refl (s : MachineState) : Kept s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨fun r hr => (b.regs r hr).trans (a.regs r hr),fun p hp => (b.mem p hp).trans (a.mem p hp)⟩

theorem Kept.ports (k : Kept s t) (p : Ports s) : Ports t :=
  ⟨(k.regs _ (by decide)).trans p.radix,(k.regs _ (by decide)).trans p.mode,
   (k.regs _ (by decide)).trans p.source,(k.regs _ (by decide)).trans p.count,
   (k.regs _ (by decide)).trans p.dest,(k.mem _ (by decide)).trans p.pad⟩

def words (hd serial : Word) (x : Label) : Nat → Word
  | 0 => hd
  | 1 => serial
  | 5 => x.lo <<< (63 : Nat)
  | 6 => (x.lo >>> (1 : Nat)) ||| (x.mid <<< (63 : Nat))
  | 7 => (x.mid >>> (1 : Nat)) ||| (x.hi <<< (63 : Nat))
  | _ => 0

def query (hd serial : Word) (x : Label) :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl (words hd serial x)

structure Cursor (s : MachineState) (i : Nat) (w : Word) (n : Nat) : Prop where
  pc : s.pc = branch n
  ports : Ports s
  base : s.getReg .x29 = baseTag i w
  current : s.getReg .x28 = tag i w n

structure Request (s t : MachineState) (serial : Word) : Prop where
  pc : t.pc = 7156
  op : fetch image t = some (.base .ECALL)
  valid : hashArgumentsValid t = true
  lane : t.getReg .x28 = serial
  exact : hashInput t = query (s.getMem 4096) serial (node s)
  kept : Kept s t

abbrev packet.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x14) (.c 1#64))
  let e1 : E := (.bin .sll (.reg .x15) (.c 63#64))
  let e2 : E := (.bin .or e0 e1)
  let e3 : E := (.bin .add (.reg .x28) (.c 0xffffffffffffff00#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1, r28 := e3 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl (.reg .x13) (.c 1#64)) (.bin .sll (.reg .x14) (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .sll (.reg .x13) (.c 63#64))), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 8#64⟩, e3)], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x1bf4#64), .ecall, 14, 14⟩
theorem packet : (symRun {} (part 151 15) (pc 151) 15) = some packet.res := by rfl

theorem prepare (a : Cursor s i w (n+1)) :
    ∃ t, Steps image s 14 14 t ∧ Request s t (tag i w n) := by
  have p := a.ports.source
  have down : s.getReg .x28 + 18446744073709551360#64 = tag i w n := by
    rw [a.current,tag,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc (baseTag i w),
      BitVec.add_assoc,show BitVec.ofNat 64 256 + 18446744073709551360#64 = 0#64 from rfl,
      BitVec.add_zero,tag]
  have ok : packet.res.obligs s := by
    simp only [Result.obligs,packet.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p]
    decide
  have trace := run 151 15 packet (by decide) s a.pc ok
  have op := symRun_ecall packet (Forward.atPart 151 15 (by decide)) s ok rfl
  let t := packet.res.toState s
  have keep : Kept s t := by
    refine ⟨SymState.regsPreserved rfl s _,?_⟩
    intro r hr
    unfold t
    apply Result.toState_getMem_frame
    simp only [packet.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,p] at hr <;> exact absurd hr (by decide)
  have ports := keep.ports a.ports
  refine ⟨t,trace,rfl,op,?_,down,?_,keep⟩
  · rw [hashArgumentsValid,ports.source,ports.count,ports.dest]; decide
  · apply hashInput_eq_mkQuery t 4096 1 le_rfl (words (s.getMem 4096) (tag i w n) (node s))
      ports.source ports.count (by decide) (by decide)
    intro j hj
    simp only [t,Result.toState_getMem,packet.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,BinOp.eval,p,down]
    interval_cases j <;> first | rfl | exact a.ports.pad

#print axioms prepare
end Alias29.U2752.Verifier.RingSibling
