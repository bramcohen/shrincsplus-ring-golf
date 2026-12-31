import SignLogHeadTrace2752
import SignLogPathCut2752
import SignLogIssueCarry2752

/-! See docs/reduction/SignLogPathCalls2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer Inputs lower resultPC)
open Uniform2752.Asked (calls calls_bind calls_pure)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.SignRows (AddressStages)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Hash} {v s t : MachineState} {l : Layer} {qs : List Query}
    {n k r : ℕ} {pairs : Lower.Pairs}

theorem through_result (a : TracePrefix h (stop l) s t n qs)
    (inputs : Inputs l r k pairs t) (pc : t.pc = resultPC l)
    (hit : t.getReg .x10 = 1) (room : n ≤ CYCLE_LIMIT) :
    queryTrace h (selfRunUntil image (stop l) CYCLE_LIMIT s) = qs := by
  obtain ⟨u,j,c,go,_,_,out⟩ := PathWindow.after_dispatch inputs pc hit
  exact a.finish go (.inl out.pc) room

theorem clean_tree {L : Type} (f : L → Place) (base i : L) (target : ℕ)
    (addr : Uniform2752.Reuse.Mask.Addr) (trace : queryTrace h (run v l target (f base)) = qs)
    (ok : ∀ q ∈ qs, permitted addr q) :
    Clean h addr (AddressStages.selectLeaf
      (fromLeaf (fun x => run v l target (f x)) base l) i) := by
  unfold Clean
  rw [leaf_calls,fromLeaf,calls_bind,calls_pure,List.append_nil,record_calls]
  change ∀ q ∈ queryTrace h (run v l target (f base)), permitted addr q
  rw [trace]
  exact ok

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
