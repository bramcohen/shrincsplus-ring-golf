import SignLogSelectedCells2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer lower resultPC Inputs)
open Attached.Route (Request Report cursor depth)
open Uniform2752.Digest (Place)
open Issue (Prefix TracePrefix TreePath Descent)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Hash} {v w s t u old decoded : MachineState} {l : Layer}
    {p base chosen : Place} {i j b n k target : ℕ} {a d : Lower.Pairs} {qs : List Query}

theorem reports_of_matched (req : Request retryExtra old decoded p n k l s)
    (path : Prefix image h (stop l) s t i) (rep : Report retryExtra p l s t)
    (cost : i + allowance p l ≤ b)
    (casesAtReturn :
      (t.getReg .x10 = 0 ∧ ∃ y j, Prefix image h (stop l) (start v base target l) y j ∧
        y.pc = resultPC l ∧ y.getReg .x10 = 0 ∧ j+4 ≤ CYCLE_LIMIT) ∨
      (t.getReg .x10 = 1 ∧ ∃ y u a d qs rs,
        Selected h v l target base base y a qs ∧ Selected h v l target chosen p u d rs ∧
        (∀ q ∈ rs, q ∈ qs) ∧
        SameCells l p u t d)) :
    Reports h v s l target p base chosen b := by
  apply reports_of_returns req path rep cost
  rcases casesAtReturn with zero | ⟨hit,y,u,a,d,qs,rs,baseRun,pick,cover,cells⟩
  · exact .inl zero
  · exact .inr ⟨hit,y,u,a,d,qs,rs,baseRun,pick,cover,pick.cells cells⟩

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
