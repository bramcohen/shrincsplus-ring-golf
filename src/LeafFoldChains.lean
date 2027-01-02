import LeafFoldCost

/-! One interface and a cost table for the 22 HT3 chains. Each trace
starts at mark zero. The per-leaf sums omit the polynomial setup
between consecutive chains and the export of the final three endpoints. -/

namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def chainPrice (m : Mode) (d : Fin 22) : Nat × Nat :=
  if hd : d.val < 13 then
    ((leftCost m + 22)*last d.val + (leftCost m + 10),
     (leftCost m + 24)*last d.val + (leftCost m + 13))
  else
    let p := Fold.price ⟨d.val - 13, by omega⟩
    let extra := 43 * leftCost m
    (p.1 + extra, p.2 + extra)

structure Complete (m : Mode) (s t : MachineState) (f d : Nat) : Prop where
  pc : t.pc = if d+1 < 22 then m.chain else m.tailPC
  digit : t.getReg .x9 = BitVec.ofNat 64 (d+1)
  ptr : Pointers m t (index f (d+1) 0)
  regs : RegsPreserved Fold.modified s t
  lo : t.getMem (endpointAddr d) = t.getReg .x13
  mid : t.getMem (endpointAddr d + 8) = t.getReg .x14
  hi : t.getMem (endpointAddr d + 16) = t.getReg .x15
  frame : ∀ a, Outside m a → a ≠ endpointAddr d → a ≠ endpointAddr d + 8 →
    a ≠ endpointAddr d + 16 → t.getMem a = s.getMem a

theorem chain_run {m : Mode} {s : MachineState} {f : Nat} (d : Fin 22)
    (ready : Ready m s f d.val 0) (hf : f < 412) (h : Hash) :
    ∃ t, Runs m h s t (chainPrice m d).1
        ((chainPrice m d).2 + last d.val * ORACLE_QUERY_RISCV_CYCLES) (last d.val) ∧
      Complete m s t f d.val := by
  unfold chainPrice
  split
  · rename_i small
    obtain ⟨t, run, done⟩ := plain_run ready hf small h
    refine ⟨t, ?_, done.pc, done.digit, done.ptr, ?_, done.lo, done.mid, done.hi, done.frame⟩
    · rw [Nat.add_mul (leftCost m + 24) ORACLE_QUERY_RISCV_CYCLES,
        Nat.mul_comm ORACLE_QUERY_RISCV_CYCLES,
        Nat.add_right_comm ((leftCost m + 24)*last d.val)] at run
      exact run
    · intro r hr
      exact done.regs r (by simp [Fold.modified] at hr; simp [dirty,hr])
  · rename_i large
    let i : Fin 9 := ⟨d.val-13, by omega⟩
    have eq : 13+i.val = d.val := by unfold i; simp; omega
    have start : Ready m s f (13+i.val) 0 := eq.symm ▸ ready
    obtain ⟨t, run, done⟩ := Fold.run i start hf h
    have last42 : last d.val = 42 := by unfold last; split <;> omega
    refine ⟨t, ?_, ?_⟩
    · rw [last42]
      obtain ⟨a,b,c,e⟩ := Fold.exact_price i
      cases m with
      | keygen => rw [a,b] at run; exact run
      | sign => rw [c,e] at run; exact run
    · rw [← eq]
      exact ⟨done.pc, done.digit, done.ptr, done.regs, done.lo, done.mid, done.hi, done.frame⟩

theorem chain_totals :
    (List.ofFn fun d : Fin 22 => last d.val).sum = 923 ∧
    (List.ofFn fun d : Fin 22 => (chainPrice .keygen d).1).sum = 35535 ∧
    (List.ofFn fun d : Fin 22 => (chainPrice .keygen d).2).sum = 39676 ∧
    (List.ofFn fun d : Fin 22 => (chainPrice .sign d).1).sum = 40260 ∧
    (List.ofFn fun d : Fin 22 => (chainPrice .sign d).2).sum = 44401 := by
  decide +kernel

end Alias29.U2752.LeafMark
