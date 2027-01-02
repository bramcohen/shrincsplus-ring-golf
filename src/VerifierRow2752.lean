import VerifierRowWalk
import VerifierRowOrder
import VerifierRowFields

/-! Execute the entire sibling part of a verifier ring row. PC 7040
receives the owner's finished node. At exit both labels are in the
order expected by the next pair or by the owner-root opening. -/
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
open OracleComp

def result (h : Hash) (s : MachineState) (i : Nat) :=
  let w := s.getMem (slot i)
  climb h (s.getMem 4096) i w (digit w) (mark s i)

def scratch :=
  [Reg.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x28,.x29]

structure Done (h : Hash) (s t : MachineState) (i : Nat) : Prop where
  next : Next t i
  owner : saved t = node s
  left : node t = leftLabel (s.getMem (slot i)) (node s) (result h s i)
  right : peer t = rightLabel (s.getMem (slot i)) (node s) (result h s i)
  ports : Ports t
  base : t.getReg .x29 = baseTag i (s.getMem (slot i))
  current : t.getReg .x28 = t.getReg .x29
  regs : RegsPreserved scratch s t
  mem : ∀ p, Safe p → t.getMem p = s.getMem p

def instructions (w : Word) := 15 + 25*digit w + orderCost w
def ordinary (w : Word) := 15 + 27*digit w + orderCost w
def cycles (w : Word) := 15 + 157*digit w + orderCost w

variable {s t u v : MachineState} {h : Hash} {i n : Nat} {w : Word}

private theorem surround (start : Steps image s 15 15 t) (middle : Trace h t u (digit w))
    (last : Steps image u (orderCost w) (orderCost w) v) :
    FixedSegment image h (Eq v) s (digit w) (ordinary w) ∧
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + instructions w) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel v)).charge (cycles w) (digit w) := by
  constructor
  · have tail : FixedSegment image h (Eq v) u 0 (orderCost w) := .steps last (.next rfl)
    have seg := FixedSegment.steps start (middle.segment.bind (by rintro _ rfl; exact tail))
    rw [Nat.add_zero,← Nat.add_assoc 15] at seg
    exact seg
  · intro fuel
    rw [show fuel+instructions w = fuel+orderCost w+25*digit w+15 by unfold instructions;omega,
      start.execute,evalWithAnswerFn_map,middle.resume,last.execute,evalWithAnswerFn_map,
      Execution.charge_charge,Execution.charge_charge, Nat.zero_add,Nat.add_zero]
    rfl

theorem execute (h : Hash) (hp : s.pc = 7040) (p : Pointers s i) (hi : i < 46) (ports : Ports s) :
    let w := s.getMem (slot i)
    ∃ v, Done h s v i ∧ FixedSegment image h (Eq v) s (digit w) (ordinary w) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + instructions w) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge (cycles w) (digit w) := by
  let w := s.getMem (slot i)
  obtain ⟨t,start,load⟩ := setup hp p hi
  have front : Cursor t i w (digit w) :=
    ⟨load.pc,⟨(load.regs _ (by decide)).trans ports.radix,(load.regs _ (by decide)).trans ports.mode,
      (load.regs _ (by decide)).trans ports.source,(load.regs _ (by decide)).trans ports.count,
      (load.regs _ (by decide)).trans ports.dest,(load.mem _).trans ports.pad⟩,load.base,load.serial⟩
  obtain ⟨u,middle,c,kept,final⟩ := walk h front hi (extractByte w 6).isLt
  have ptr : Pointers u i :=
    ⟨(kept.regs _ (by decide)).trans ((load.regs _ (by decide)).trans p.row),
     (kept.regs _ (by decide)).trans ((load.regs _ (by decide)).trans p.index),
     (kept.regs _ (by decide)).trans ((load.regs _ (by decide)).trans p.sibling)⟩
  have row : u.getMem (slot i) = w := by
    exact (kept.mem _ (.inr (.inr (.inr (by rw [slot_nat hi];omega))))).trans (load.mem _)
  have ready := order c.pc ptr hi
  dsimp only at ready
  rw [row] at ready
  obtain ⟨v,last,next,right,left,regs,mem⟩ := ready
  have temp : saved u = node s := by
    rw [← load.original, saved, saved, kept.regs .x20 (by decide), kept.regs .x21 (by decide),
      kept.regs .x22 (by decide)]
  rw [load.mem,load.current] at final
  rw [temp,final] at left right
  have tags := (regs .x29 (by decide)).trans c.base
  refine ⟨v,⟨next,?_,left,right,?_,tags,?_,?_,?_⟩,surround start middle last⟩
  · rw [← temp,saved,saved,regs .x20 (by decide), regs .x21 (by decide),regs .x22 (by decide)]
  · exact ⟨(regs _ (by decide)).trans c.ports.radix,(regs _ (by decide)).trans c.ports.mode,
      (regs _ (by decide)).trans c.ports.source,(regs _ (by decide)).trans c.ports.count,
      (regs _ (by decide)).trans c.ports.dest,(mem _).trans c.ports.pad⟩
  · rw [regs .x28 (by decide),c.current,tag_zero,tags]
  · intro r hr
    cases r <;> first | exact absurd (by decide) hr |
      exact (regs _ (by decide)).trans ((kept.regs _ (by decide)).trans (load.regs _ (by decide)))
  · exact fun r safe => (mem _).trans ((kept.mem r safe).trans (load.mem _))

theorem result_of_record (h : Hash) {v : Nat} (row : s.getMem (slot i) = Forward.item t i)
    (a : Combine.record s (Combine.slot 0x2000 (i+1)) = v) :
    result h s i = climb h (s.getMem 4096) i (Forward.item t i)
      (t.getByte (Forward.digitAt i)).toNat (ofField v) := by
  simp only [result,row,(metadata t i).2.2,mark_of_record a]

end Alias29.U2752.Verifier.RingSibling
