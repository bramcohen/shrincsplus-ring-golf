import HT3CoeffFrame
import HT3KeygenLeaf

/-! Derive the keygen triple for every position in a group from the
PRF replies and one coefficient conversion. -/

namespace Alias29.U2752.Keygen.HT3Triple
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree
open LeafMark
open Signer
open Signer.HT3Coeff (Earlier Table earlier_triple number)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {g j X : Nat} {h : Hash} {seed : BitVec 128}

open LeafAll (ordinarySteps leafSteps extra)

def Outputs (h : Hash) (t : MachineState) (g start X : Nat) : Prop :=
  ∀ j, start ≤ j → j < LeafMark.size g →
    HT3Marks.Triple t (12*g+j) (Top.triple (HT3Marks.value h g j X))

private theorem before (q : LeafAll.Outcome .keygen h s t g j) :
    Earlier s t (12*g+j) := by
  intro p lo hi
  apply q.frame
  unfold LeafAll.OutsideLeaf LeafAll.OutsideLoop Outside
  exact ⟨⟨⟨by omega,by simp⟩,by omega⟩,.inl hi⟩

private theorem leaves (n : Nat) (cur : LeafAll.Entry .keygen s g j)
    (stop : j+(n+1) = LeafMark.size g) (table : Table s g X) :
    ∃ t c b, Runs .keygen h s t (ordinarySteps .keygen g * (n+1) + extra g) c b ∧
      Earlier s t (12*g+j) ∧ Outputs h t g j X := by
  induction n generalizing s j with
  | zero =>
    obtain ⟨t,run,q,out⟩ := leaf cur (by omega) table h
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost,if_neg (show ¬ j+1 < LeafMark.size g by omega),extra]
      split <;> rfl
    have cost : leafSteps .keygen g j = ordinarySteps .keygen g * (0+1) + extra g := by
      rw [leafSteps,tailCost,ordinarySteps,Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
    rw [cost] at run
    refine ⟨t,_,_,run,before q,?_⟩
    intro i lo hi
    have eq : i = j := by omega
    exact eq.symm ▸ out
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    obtain ⟨u,run,q,out⟩ := leaf cur (by omega) table h
    obtain ⟨t,_,_,tail,kept,outputs⟩ :=
      ih (q.next_leaf more) (by omega) (table.follow q)
    have path := LeafAll.join run tail
    have cost : leafSteps .keygen g j = ordinarySteps .keygen g := by
      rw [leafSteps,exitCost,if_pos more]
      rfl
    rw [cost] at path
    refine ⟨t,_,_,LeafAll.price_eq path ?_ rfl rfl,?_,?_⟩
    · rw [Nat.mul_succ _ (n+1)]
      omega
    · intro p lo hi
      exact (kept p lo (by omega)).trans (before q p lo hi)
    · intro i lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl|lt
      · exact earlier_triple out kept (by omega) (by unfold LeafMark.size at more; omega)
      · exact outputs i lt hi

/-- Match the final register and memory state with the existing
interpreter trace by evaluating both at zero remaining fuel. -/
theorem from_part (q : LeafAll.Part .keygen h seed g s u t) :
    Outputs h t g 0 (number h seed g) := by
  obtain ⟨v,convert,c⟩ := LeafAll.convert (LeafAll.CoeffEntry.of_prf q.entry)
  have := q.bound
  have size : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  obtain ⟨w,_,_,tail,_,out⟩ := leaves (h := h) (LeafMark.size g - 1) c.first (by omega)
    (HT3Coeff.converted_for q.entry c).1
  rw [show LeafMark.size g - 1 + 1 = LeafMark.size g by omega] at tail
  have path := LeafAll.join (LeafAll.steps convert) tail
  have eq : w = t := congrArg Execution.state ((path 0).symm.trans (q.leaves 0))
  exact eq ▸ out

#print axioms from_part
end Alias29.U2752.Keygen.HT3Triple
