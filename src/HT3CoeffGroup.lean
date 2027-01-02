import HT3CoeffFrame

/-! Compute every leaf in a group from one coefficient conversion.
The last leaf takes the extra group dispatch instructions. -/

namespace Alias29.U2752.Signer.HT3Coeff
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open LeafAll (prologue)
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open LeafAll (ordinarySteps leafSteps extra)

variable {s t u : MachineState} {g j n X : Nat} {h : Hash} {seed : BitVec 128}

def Outputs (h : Hash) (t : MachineState) (g start X : Nat) : Prop :=
  ∀ j, start ≤ j → j < LeafMark.size g →
    Output t (12*g+j) (HT3Marks.value h g j X)

/-- Suffix of a group, including the last leaf. Reuse the existing
instruction counts to identify its precise final state. -/
theorem leaves (n : Nat) (cur : LeafAll.Entry .sign s g j)
    (stop : j+(n+1) = LeafMark.size g) (table : Table s g X) (h : Hash) :
    ∃ t, Retained.Trace h s t (ordinarySteps .sign g * (n+1) + extra g) ∧
      Kept s t (12*g+j) ∧ Outputs h t g j X := by
  induction n generalizing s j with
  | zero =>
    obtain ⟨t,q⟩ := HT3Marks.run cur (by omega) table.tree table.coeff h
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost,if_neg (show ¬ j+1 < LeafMark.size g by omega),extra]
      split <;> rfl
    have cost : leafSteps .sign g j = ordinarySteps .sign g * (0+1) + extra g := by
      rw [leafSteps,tailCost,ordinarySteps,Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
    refine ⟨t,cost ▸ q.retained.trace,Kept.leaf q,?_⟩
    intro i lo hi
    have : i = j := by omega
    subst i
    exact ⟨q.bank,q.triple⟩
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    obtain ⟨u,q⟩ := HT3Marks.run cur (by omega) table.tree table.coeff h
    obtain ⟨t,tail,kept,outputs⟩ := ih (q.actual.next_leaf more) (by omega) (table.next q.actual)
    have cost : leafSteps .sign g j = ordinarySteps .sign g := by
      rw [leafSteps,exitCost,if_pos more]
      rfl
    have trace := q.retained.trace.trans tail
    rw [cost] at trace
    refine ⟨t,?_,(Kept.leaf q).trans kept (by omega),?_⟩
    · rw [Nat.mul_succ _ (n+1), Nat.add_comm _ (ordinarySteps .sign g),Nat.add_assoc]
      exact trace
    · intro i lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl|lt
      · have first : Output u (12*g+j) (HT3Marks.value h g j X) := ⟨q.bank,q.triple⟩
        exact first.keep kept (by omega) (by unfold LeafMark.size at more; omega)
      · exact outputs i lt hi

/-- The caller has just received its group of PRF answers. -/
theorem from_answers {as : List (BitVec 256)}
    (q : TreeLeaf.Coefficients (prologue .sign) s g as) (hg : g < 35)
    (path : Retained.Trace h s t (LeafAll.groupSteps .sign g)) :
    Outputs h t g 0 (joinAns as) := by
  obtain ⟨u,convert,c⟩ := LeafAll.convert (LeafAll.CoeffEntry.of_prf q)
  have size : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  obtain ⟨v,tail,_,out⟩ := leaves (LeafMark.size g - 1) c.first (by omega) (converted q c).1 h
  rw [show LeafMark.size g - 1 + 1 = LeafMark.size g by omega] at tail
  have trace := (Retained.ordinary convert).trans tail
  have eq := trace.unique path
  exact eq ▸ out

theorem from_part (q : LeafAll.Part .sign h seed g s u t) :
    Outputs h t g 0 (number h seed g) :=
  from_answers q.entry q.bound ⟨_,_,q.leaves⟩

/-- From the PRF loop head to the next group or the caller. -/
theorem group (entry : TreeLeaf.Ready (prologue .sign) s g) (hg : g < 35)
    (key : TreeLeaf.Seed s seed) (h : Hash) :
    ∃ u t, LeafAll.Part .sign h seed g s u t ∧
      Runs .sign h s t (LeafAll.partSteps .sign g) (LeafAll.partCycles .sign g)
        (LeafAll.partBlocks g) ∧ Outputs h t g 0 (number h seed g) := by
  obtain ⟨u,t,q⟩ := LeafAll.part entry hg key h
  exact ⟨u,t,q,q.trace,from_part q⟩

theorem full_cost (hg : g < 34) :
    LeafAll.partSteps .sign g = 910276 ∧ LeafAll.partCycles .sign g = 2595559 ∧
    LeafAll.partBlocks g = 11089 := by
  obtain ⟨_,_,steps,cycles,blocks⟩ := LeafAll.full_prices hg
  have len : TreeLeaf.size g = 12 := full_size hg
  simp only [LeafAll.partSteps,LeafAll.partCycles,LeafAll.partBlocks,
    TreeLeaf.groupCost,TreeLeaf.capStep,TreeLeaf.calls,steps,cycles,blocks,len,
    if_neg (show g ≠ 34 by omega)]
  decide

theorem short_cost :
    LeafAll.partSteps .sign 34 = 215892 ∧ LeafAll.partCycles .sign 34 = 737535 ∧
    LeafAll.partBlocks 34 = 3697 := by decide

#print axioms leaves
#print axioms from_answers
#print axioms group
#print axioms full_cost
#print axioms short_cost
end Alias29.U2752.Signer.HT3Coeff
