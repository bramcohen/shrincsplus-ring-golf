import Uniform2752JoinEdges

/-! Compose the local HASH counts in descending order. The root has
no output buffer and is excluded from this traversal. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open Signer.Scan.RingRows (Run)
open TopBatch (w small)
open TopSeek (loc)
open LowerSeek (matchedIndex)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

def cost (charge : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => charge (n+2) + cost charge n

structure Plan where
  child : Nat → Child
  label : Nat → Nat
  charge : Nat → Nat

variable {l : Layer} {initial s : MachineState} {j : Nat} {q : Hash} {p : Plan}

def CanFinish (p : Plan) (l : Layer) (q : Hash) (initial : MachineState) (j : Nat) :=
  ∀ s, Cursor l initial j s → Suffix l p.child p.label j s →
    ∃ t, Run q s t (p.charge j) ∧ Move l j s t ∧ Saved l j t (p.label j) (p.child j) ∧ Edges l p.child j t

theorem descend (localRun : ∀ j, 2 ≤ j → j < count l → CanFinish p l q initial j)
    (hi : j+1 < count l) (cursor : Cursor l initial (j+1) s)
    (suffix : Suffix l p.child p.label (j+1) s) (forest : Forest l p.child (j+1) s) :
    ∃ t, Run q s t (cost p.charge j) ∧ Cursor l initial 1 t ∧ Suffix l p.child p.label 1 t ∧ Forest l p.child 1 t := by
  induction j generalizing s with
  | zero => exact ⟨s,.steps (Steps.refl _),cursor,suffix,forest⟩
  | succ j ih =>
    obtain ⟨u,run,move,saved,edges⟩ := localRun _ (by omega) hi s cursor suffix
    obtain ⟨t,tail,root,all⟩ := ih (by omega) (cursor.push move (by omega) hi)
      (suffix.push move saved) (forest.push suffix move edges)
    exact ⟨t,run.trans tail,root,all⟩

theorem batch (localRun : ∀ j, 2 ≤ j → j < count l → CanFinish p l q initial j)
    (pc : initial.pc = seekPC l) (frame : initial.getReg .x4 = w (base (count l-1)))
    (mode : initial.getReg .x7 = 1) (root : initial.getReg .x6 = 0x92040)
    (ports : TopHash.Ports initial) :
    ∃ t, Run q initial t (cost p.charge (count l-2)) ∧
      Cursor l initial 1 t ∧ Suffix l p.child p.label 1 t ∧ Forest l p.child 1 t := by
  have lo : 3 ≤ count l := by cases l <;> decide
  have eq : count l-2+1 = count l-1 := by omega
  refine descend localRun (by omega) ?_ ?_ ?_
  · rw [eq]
    refine ⟨?_,frame,fun _ => mode,root,rfl,rfl,fun _ _ _ => rfl,ports,rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    rw [entry,if_neg (by omega),pc]
  all_goals intro i lt hi;omega

#print axioms batch
end
end Alias29.U2752.JoinSweep
