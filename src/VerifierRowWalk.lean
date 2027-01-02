import VerifierRowReply
import VerificationFixedHash

/-! All sibling calls under one fixed answer function. Count ordinary
cycles separately from the one-block HASH charges. -/
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
open OracleComp

def climb (h : Hash) (hd : Word) (i : Nat) (w : Word) : Nat → Label → Label
  | 0, x => x
  | n+1, x => climb h hd i w n (decode (h (query hd (tag i w n) x)))

structure Trace (h : Hash) (s t : MachineState) (n : Nat) : Prop where
  segment : FixedSegment image h (Eq t) s n (27*n)
  resume : ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+25*n) s) =
    (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (157*n) n

variable {s t u v : MachineState} {i n : Nat} {w : Word} {h : Hash}

private theorem Trace.more (start : Steps image s 14 14 t)
    (op : fetch image t = some (.base .ECALL)) (mode : t.getReg .x5 = 0)
    (valid : hashArgumentsValid t = true) (one : (hashInput t).blocks = 1)
    (finish : Steps image (writeHash t (h (hashInput t))) 10 13 u)
    (rest : Trace h u v n) : Trace h s v (n+1) := by
  constructor
  · have seg := FixedSegment.steps start (FixedSegment.hash op mode valid
      (FixedSegment.steps finish rest.segment))
    rw [one, show 1+n = n+1 by omega, show 14+(13+27*n) = 27*(n+1) by omega] at seg
    exact seg
  · intro fuel
    rw [show fuel+25*(n+1) = fuel+25*n+10+1+14 by omega, start.execute, evalWithAnswerFn_map,
      evaluated_hash_step h _ op mode valid, one, finish.execute, evalWithAnswerFn_map,
      rest.resume, Execution.charge_charge, Execution.charge_charge, Execution.charge_charge]
    change Execution.charge _ (14+130+13+157*n) (0+1+0+n) = _
    rw [show 14+130+13+157*n = 157*(n+1) by omega, show 0+1+0+n=n+1 by omega]

/-- The zero case starts at PC 7200. A nonzero digit leads to exactly
that many HASH calls, ending with serial equal to the base. -/
theorem walk (h : Hash) (a : Cursor s i w n) (hi : i < 46) (hn : n < 256) :
    ∃ t, Trace h s t n ∧ Cursor t i w 0 ∧ Kept s t ∧
      node t = climb h (s.getMem 4096) i w n (node s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s,⟨.next rfl,fun fuel => ?_⟩,a,Kept.refl _,rfl⟩
    simp only [Nat.mul_zero,Nat.add_zero,Execution.charge_zero]
  | succ n ih =>
    obtain ⟨t,start,r⟩ := prepare a
    obtain ⟨u,finish,b,eq,kept⟩ := r.reply a hi (by omega) (h (hashInput t))
    obtain ⟨v,rest,c,more,res⟩ := ih b (by omega)
    have one : (hashInput t).blocks = 1 := by rw [r.exact];rfl
    refine ⟨v,Trace.more start r.op (r.kept.ports a.ports).mode r.valid one finish rest,
      c,kept.trans more,?_⟩
    rw [res,eq,r.exact,kept.mem _ (by decide),climb]

end Alias29.U2752.Verifier.RingSibling
