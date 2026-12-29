import SignLogChainAgreement2752
import SignLogIssueStages2752

/-! Supply the physical clauses of Pass and the final Finish clause
of agreement. See SignLogAgreement2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.KeygenPath (queryTrace)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Hash} {s t u v : MachineState} {l : Layer}
    {i j n b : ℕ} {base chosen : Place} {next : Ready}

theorem PairEnd.finish_paths (d : PairEnd u v n) (h : Hash) :
    ∃ x y, Prefix image h ownerStop u x n ∧ Prefix image h ownerStop v y n ∧
      Endpoint image ownerStop x ∧ Endpoint image ownerStop y ∧ Finish x y := by
  cases d with
  | accept a c ok ok' =>
    exact ⟨_,_,packed a ok,packed c ok',Or.inr ⟨packed_op _,rfl⟩,
      Or.inr ⟨packed_op _,rfl⟩,rfl,rfl,rfl⟩
  | refuse a c no no' mode =>
    exact ⟨_,_,rejected a no,rejected c no',Or.inl (Or.inr rfl),
      Or.inl (Or.inr rfl),rfl,mode,no.trans no'.symm⟩
  | stop a c mode code =>
    have right : ownerStop v := by unfold ownerStop; rw [← c]; exact a
    exact ⟨u,v,Prefix.refl,Prefix.refl,Or.inl a,Or.inl right,c,mode,code⟩

theorem PairEnd.finish (d : PairEnd u v n)
    (left : Prefix image h ownerStop s u i) (right : Prefix image h ownerStop t v j)
    (small : i+n ≤ CYCLE_LIMIT) (small' : j+n ≤ CYCLE_LIMIT) (cap : i+n ≤ b) :
    Finish (haltRun h s).1 (haltRun h t).1 ∧ (haltRun h s).2.steps ≤ b := by
  obtain ⟨x,y,px,py,ex,ey,same⟩ := d.finish_paths h
  obtain ⟨a,cost⟩ := owner_result (left.trans px) ex small
  have c := (owner_result (right.trans py) ey small').1
  rw [a,c,cost]
  exact ⟨same,cap⟩

theorem pass_of_path {target : ℕ}
    (build : (evalWithAnswerFn h (run v l target base)).1.pc = successPC l →
      (∀ q ∈ queryTrace h (run v l target chosen), q ∈ queryTrace h (run v l target base)) ∧
      ∃ t i, TreePath h l s t i ∧ i ≤ b ∧
        next (readTarget (evalWithAnswerFn h (run v l target chosen)).1) t)
    (small : b ≤ CYCLE_LIMIT) : Pass h v s l target base chosen next b := by
  unfold Pass
  intro rep pick actual hit
  obtain ⟨cover,t,i,path,cost,ok⟩ := build hit
  obtain ⟨state,steps⟩ := path.result (cost.trans small)
  refine ⟨cover,?_⟩
  unfold actual
  rw [state,steps]
  exact ⟨ok,cost⟩

#print axioms PairEnd.finish_paths
#print axioms PairEnd.finish
#print axioms pass_of_path
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
