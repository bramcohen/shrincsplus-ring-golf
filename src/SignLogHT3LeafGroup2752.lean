import SignLogHT3LeafVia2752
import HT3CoeffGroup

/-! See SignLogHT3LeafSeek2752, group concatenation. -/
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark Signer.HT3Coeff
open Uniform2752.Asked (calls)
open LeafAll (digits prologue ordinarySteps leafSteps extra)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {s t u : MachineState} {g j n X : Nat} {h : Hash} {seed : BitVec 128}

def portion (h : Hash) (g : Nat) (co : List Nat) : Nat → Nat → List Query
  | _, 0 => []
  | j, n+1 => calls h (Top.leafMarks (12*g+j) co) ++ portion h g co (j+1) n

theorem portion_calls (n : Nat) (cur : LeafAll.Entry .sign s g j)
    (stop : j+(n+1) = LeafMark.size g) (table : Table s g X) (h : Hash) :
    ∃ t, Part h s t (ordinarySteps .sign g * (n+1) + extra g)
      (portion h g (coefsOf (digits g) X) j (n+1)) := by
  induction n generalizing s j with
  | zero =>
    obtain ⟨t,_,a⟩ := leaf_calls cur (by omega) table.tree table.coeff h
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost,if_neg (show ¬ j+1 < LeafMark.size g by omega),extra]
      split <;> rfl
    have cost : leafSteps .sign g j = ordinarySteps .sign g * (0+1) + extra g := by
      rw [leafSteps,tailCost,ordinarySteps,Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
    rw [cost] at a
    rw [portion,portion,List.append_nil]
    exact ⟨t,a⟩
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    obtain ⟨u,q,a⟩ := leaf_calls cur (by omega) table.tree table.coeff h
    obtain ⟨t,tail⟩ := ih (q.actual.next_leaf more) (by omega) (table.next q.actual)
    have cost : leafSteps .sign g j = ordinarySteps .sign g := by
      rw [leafSteps,exitCost,if_pos more]
      rfl
    rw [cost] at a
    rw [Nat.mul_succ _ (n+1), Nat.add_comm _ (ordinarySteps .sign g),Nat.add_assoc,portion]
    exact ⟨t,a.trans tail⟩

theorem from_answers_calls {as : List (BitVec 256)}
    (q : TreeLeaf.Coefficients (prologue .sign) s g as) (hg : g < 35)
    (path : Retained.Trace h s t (LeafAll.groupSteps .sign g)) :
    Part h s t (LeafAll.groupSteps .sign g)
      (portion h g (coefsOf (digits g) (joinAns as)) 0 (LeafMark.size g)) := by
  obtain ⟨u,convert,c⟩ := LeafAll.convert (LeafAll.CoeffEntry.of_prf q)
  have size : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  obtain ⟨v,tail⟩ := portion_calls (LeafMark.size g - 1) c.first (by omega) (converted q c).1 h
  rw [show LeafMark.size g - 1 + 1 = LeafMark.size g by omega] at tail
  have part := Part.before (Retained.ordinary convert) tail
  have eq := part.run.unique path
  subst v
  exact part

#print axioms portion_calls
#print axioms from_answers_calls
end Alias29.U2752.SignerLog.LeafSeek
