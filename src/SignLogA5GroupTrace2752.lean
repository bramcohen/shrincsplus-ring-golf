import SignLogA5ViaTrace2752
import HT3CoeffGroup

/-! One coefficient group after the PRF. See SignLogA5GroupTrace2752.md. -/
namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Uniform2752.Asked (calls)
open HT3.Launch.Group (CallTrace)
open LeafMark
open LeafAll (digits leafSteps ordinarySteps extra)
open HT3Coeff (number converted Table)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
noncomputable section

def leafCalls (h : Hash) (f : Nat) : Nat → List Nat → List Query
  | 0, _ => []
  | k+1, co => calls h (Top.leafMarks f co) ++ leafCalls h (f+1) k co

variable {s u t : MachineState} {g j X : Nat} {h : Hash} {seed : BitVec 128}

theorem groupLeaves (n : Nat) (cur : LeafAll.Entry .sign s g j)
    (stop : j+(n+1) = LeafMark.size g) (table : Table s g X) (h : Hash) :
    ∃ t, Retained.Trace h s t (ordinarySteps .sign g * (n+1) + extra g) ∧
      CallTrace .sign h s t (ordinarySteps .sign g * (n+1) + extra g)
        (leafCalls h (12*g+j) (n+1) (coefsOf (digits g) X)) := by
  induction n generalizing s j with
  | zero =>
    obtain ⟨t,q,trace⟩ := leafTrace cur (by omega) table.tree table.coeff h
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost,if_neg (show ¬ j+1 < LeafMark.size g by omega),extra]
      split <;> rfl
    have cost : leafSteps .sign g j = ordinarySteps .sign g * (0+1) + extra g := by
      rw [leafSteps,tailCost,ordinarySteps,Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
    rw [← cost,leafCalls,leafCalls,List.append_nil]
    exact ⟨t,q.retained.trace,trace⟩
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    obtain ⟨u,q,trace⟩ := leafTrace cur (by omega) table.tree table.coeff h
    obtain ⟨t,tail,callsTail⟩ := ih (q.actual.next_leaf more) (by omega) (table.next q.actual)
    have cost : leafSteps .sign g j = ordinarySteps .sign g := by
      rw [leafSteps,exitCost,if_pos more]
      rfl
    have run := q.retained.trace.trans tail
    have all := trace.trans callsTail
    rw [cost] at run all
    rw [Nat.mul_succ _ (n+1), Nat.add_comm _ (ordinarySteps .sign g),Nat.add_assoc,
      leafCalls, Nat.add_assoc (12*g) j 1]
    exact ⟨t,run,all⟩

theorem afterPrf (q : LeafAll.Part .sign h seed g s u t) :
    CallTrace .sign h u t (LeafAll.groupSteps .sign g)
      (leafCalls h (12*g) (LeafMark.size g) (coefsOf (digits g) (number h seed g))) := by
  obtain ⟨w,convert,c⟩ := LeafAll.convert (LeafAll.CoeffEntry.of_prf q.entry)
  have size : 0 < LeafMark.size g := by have := q.bound; unfold LeafMark.size; omega
  obtain ⟨v,tail,trace⟩ := groupLeaves (LeafMark.size g - 1) c.first (by omega)
    (converted q.entry c).1 h
  rw [show LeafMark.size g - 1 + 1 = LeafMark.size g by omega] at tail trace
  have run := (Retained.ordinary convert).trans tail
  have path : Retained.Trace h u t (LeafAll.groupSteps .sign g) := ⟨_,_,q.leaves⟩
  have eq := run.unique path
  subst v
  exact (CallTrace.steps convert).trans trace

#print axioms groupLeaves
#print axioms afterPrf
end
end Alias29.U2752.Signer.HT3Marks.Ordered
