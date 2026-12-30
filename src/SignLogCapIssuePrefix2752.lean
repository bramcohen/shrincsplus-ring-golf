import Uniform2752KeygenLaunch
import IssuedPaths

/-! See docs/reduction/SignLogCapIssueLoop2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem stopped (image : Image) (h : Hash) (stop : MachineState → Prop)
    (k : ℕ) (s : MachineState) :
    Issued.Path h image False
      (fun t => t = (evalWithAnswerFn h (selfRunUntil image stop k s)).1) s := by
  induction k generalizing s with
  | zero => exact .next rfl
  | succ k ih =>
    simp only [selfRunUntil]
    split
    · exact .next rfl
    split
    · exact .next rfl
    · rename_i op
      split
      · rename_i valid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_map]
        exact .hash ⟨op,valid.1,valid.2,rfl⟩ (ih _)
      · exact .next rfl
    · rename_i i _ op
      split
      · exact .next rfl
      · rename_i u step
        simp only [evalWithAnswerFn_map]
        exact .steps (.step op step (.refl u)) (ih u)

end Alias29.U2752.SignerLog.CapIssue
