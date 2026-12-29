import SignLogHT3LeafGroup2752

/-! Exact fuel for a group PRF. See SignLogHT3LeafSeek2752. -/
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Asked (calls calls_bind calls_pure)
open Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s t u : MachineState} {h : Hash} {seed : BitVec 128} {g : Nat}
  {α : Type} {A : OracleComp HashSpec α}

private theorem same_calls {R : Execution → α → Nat → Nat → Prop}
    {x : OracleComp HashSpec Execution} (sim : ExecSim R x A) :
    calls h x = calls h A := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: calls h (f (h q)) = q :: calls h (g (h q))
    rw [ih]

theorem exact_sim {im : Image} {M : Nat} {P : MachineState → α → ExecCost → Prop}
    (sim : SimRun im s A M P) (eq : ∀ t a c, P t a c → c.steps = M) (h : Hash) :
    calls h (Riscv.execute im M s) = calls h A := by
  have cut : ExecSim (fun _ _ _ _ => True) (Riscv.execute im M s) A := by
    rw [← bind_pure A]
    apply sim M le_rfl pure
    rintro t a c ⟨post,_⟩ _
    rw [eq t a c post,Nat.sub_self,Riscv.execute]
    exact .pure trivial
  exact same_calls cut

def batch (h : Hash) (seed : BitVec 128) (g : Nat) :=
  calls h (coefsM seed 3 0 g) ++
    portion h g (evalWithAnswerFn h (coefsM seed 3 0 g)) 0 (LeafMark.size g)

theorem batch_calls (q : LeafAll.Part .sign h seed g s u t) :
    Part h s t (LeafAll.partSteps .sign g) (batch h seed g) := by
  have sim := TreeLeaf.run_group TreeLeaf.signer_at q.ready q.bound q.key
  have eq := exact_sim sim (fun _ _ _ p => congrArg ExecCost.steps p.2.2) h
  have a : Part h s u (TreeLeaf.groupCost g).steps (calls h (coefsM seed 3 0 g)) := by
    refine ⟨⟨_,_,q.prf⟩,?_⟩
    rw [coefsM,calls_bind,calls_pure,List.append_nil]
    change (calls h (TreeLeaf.queries seed g)).Sublist
      (calls h (Riscv.execute Signer.image (TreeLeaf.groupCost g).steps s))
    rw [eq]
  have b := from_answers_calls q.entry q.bound (h := h) (t := t) ⟨_,_,q.leaves⟩
  rw [batch,Signer.HT3Coeff.ideal]
  exact a.trans b

#print axioms exact_sim
#print axioms batch_calls
end Alias29.U2752.SignerLog.LeafSeek
