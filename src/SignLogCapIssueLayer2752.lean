import SignLogIndexedRequest2752
import SignLogPathReport2752
import SignLogCapIssuePeel2752
import SignSaltPath

/-! One HT layer of the successful S11 trace (route C,
docs/reduction/SignLogCapIssueTrace2752.md): from a request to its report by the
stopped prefix kept in `Span`, then on tag one through the handoff to the
following checkpoint, as nonrejecting paths. The report and handoff data are kept. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer Handoff)
open Attached.Route (Request Report Following SameSalt)
open SignerLog.Scan.Offers (SearchAfter)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {old decoded s : MachineState} {h : Hash} {p : Uniform2752.Digest.Place}
    {n k : ℕ} {l : Layer}

theorem layer_report (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (run : SearchAfter h p l s) :
    ∃ t, Arrived s h t ∧ Report LogCap.extra p l s t ∧ allCounts (Bitmap.mem t) ∧
      SameSalt s t := by
  obtain ⟨t,out,keep,counts,span⟩ := SignerLog.Scan.Offers.request_steps req tab run
  obtain ⟨i,qs,pre,_,_⟩ := span.path
  refine ⟨t,arrived_of_prefix pre,out,counts,keep _ ?_,keep _ ?_⟩ <;>
    exact .inr (.inr (.inl (by decide)))

theorem layer_next (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (run : SearchAfter h p l s) :
    ∃ t, Arrived s h t ∧ Report LogCap.extra p l s t ∧ allCounts (Bitmap.mem t) ∧
      SameSalt s t ∧
      (t.getReg .x10 = 1 → ∃ u j c pairs, Steps SignerLog.History.im t j c u ∧
        Handoff l (Attached.Route.row p l) (Attached.Route.cursor p l) pairs t u ∧
        Following LogCap.extra old decoded p n k l u) := by
  obtain ⟨t,arr,out,counts,salt⟩ := layer_report req tab run
  refine ⟨t,arr,out,counts,salt,fun one => ?_⟩
  obtain ⟨u,j,c,pairs,run,_,_,hand,next,_⟩ := SignerLog.Scan.PathWindow.report req out one
  exact ⟨u,j,c,pairs,run,hand,next⟩

/-- The same, peeled off the given trace to a successful halt T: each endpoint keeps
`Arrived · h T` (worker 2: carry Arrived at every endpoint). -/
theorem layer_peel {T : MachineState} (run : Arrived s h T)
    (halt : Issued.Halt SignerLog.History.im T)
    (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (search : SearchAfter h p l s) :
    ∃ t, Arrived t h T ∧ Report LogCap.extra p l s t ∧ allCounts (Bitmap.mem t) ∧
      SameSalt s t ∧
      (t.getReg .x10 = 1 → ∃ u pairs, Arrived u h T ∧ SameSalt s u ∧
        Handoff l (Attached.Route.row p l) (Attached.Route.cursor p l) pairs t u ∧
        Following LogCap.extra old decoded p n k l u) := by
  obtain ⟨t,arr,out,counts,salt,next⟩ := layer_next req tab search
  have here : Arrived t h T := Arrived.peel arr run halt
  refine ⟨t,here,out,counts,salt,fun one => ?_⟩
  obtain ⟨u,j,c,pairs,steps,hand,fol⟩ := next one
  exact ⟨u,pairs,peel_steps here halt steps,salt.trans (SameSalt.lower hand),hand,fol⟩

#print axioms layer_report
#print axioms layer_next
#print axioms layer_peel
end Alias29.U2752.SignerLog.CapIssue
