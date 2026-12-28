import Uniform2752JoinReserve

/-! The physical recovery walk pays at most the remaining allowance
even when the filtered lists and their lengths depend on the hash. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small read)
open JoinSweep (Cursor Suffix Plan)
open RingRows (Run)
open JoinSweep (buffer cost CanFinish)
open LowerFrames (seekPC)
open Uniform2752.Digest (Place)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {l : Layer} {plan : Plan} {p : Place}

variable {q : Hash}


open JoinSweep.Physical (reserve residual)
variable {init : MachineState} {I : Nat → MachineState → Prop} {j : Nat}

def LocalRecovery (q : Hash) (l : Layer) (init : MachineState)
    (I : Nat → MachineState → Prop) :=
  ∀ i, 2 ≤ i → i < LowerFrames.count l → ∀ s, Cursor l init i s → I i s →
    ∃ t k, Run q s t k ∧ k ≤ residual l init i ∧ JoinSweep.Move l i s t ∧ I (i-1) t

theorem LocalRecovery.descend (walk : LocalRecovery q l init I)
    (hi : j+1 < LowerFrames.count l) (cur : Cursor l init (j+1) s) (live : I (j+1) s) :
    ∃ t k, Run q s t k ∧ k ≤ JoinSweep.cost (residual l init) j ∧ Cursor l init 1 t ∧ I 1 t := by
  induction j generalizing s with
  | zero => exact ⟨s,0,.steps (Steps.refl _),le_rfl,cur,live⟩
  | succ j ih =>
    obtain ⟨u,k,path,le,move,next⟩ := walk _ (by omega) hi s cur live
    obtain ⟨t,m,tail,bound,root,last⟩ := ih (by omega) (cur.push move (by omega) hi) next
    exact ⟨t,k+m,path.trans tail,Nat.add_le_add le bound,root,last⟩

theorem LocalRecovery.run (walk : LocalRecovery q l init I)
    (live : I (LowerFrames.count l-1) init)
    (pc : init.pc = seekPC l) (frame : init.getReg .x4 = w (LowerFrames.base (LowerFrames.count l-1)))
    (mode : init.getReg .x7 = 1) (root : init.getReg .x6 = 0x92040)
    (ports : TopHash.Ports init) (ctrl : init.getReg .x3 = 0xb2000)
    (env : Environment l init)
    (grid : ∀ t, Cursor l init 1 t → I 1 t → Grid p l t) :
    ∃ t n, Run q init t n ∧ n ≤ reserve l init + slots init ∧ End p l init t := by
  have lo : 3 ≤ LowerFrames.count l := by cases l <;> decide
  have eq : LowerFrames.count l-2+1 = LowerFrames.count l-1 := by omega
  have first : Cursor l init (LowerFrames.count l-1) init := by
    refine ⟨?_,frame,fun _ => mode,root,rfl,rfl,fun _ _ _ => rfl,ports,rfl,
      fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    rw [JoinSweep.entry,if_neg (by omega),pc]
  obtain ⟨t,k,path,le,cur,last⟩ := walk.descend (s := init) (j := LowerFrames.count l-2)
    (by omega) (by rw [eq];exact first) (by rw [eq];exact live)
  have tr := returned_transfer path cur
  obtain ⟨u,m,tail,bound,done⟩ := Batch.run q (grid t cur last) (returned_start cur ctrl) (tr.env env)
  rw [tr.slots_eq] at bound
  exact ⟨u,k+m,path.trans tail,Nat.add_le_add le bound,done.pre tr.frame⟩

#print axioms LocalRecovery.run
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
