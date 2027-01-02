import SignLogCapEntry2752
import SignLogCapMomentTopTrace2752
import SignLogCapMomentSetup2752

/-! FirstCutSetup2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Uniform2752.Asked (calls)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
variable {D : Finset Query}

open SignerLog.HT3Return (LivePath)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)

theorem fixed_of_ordered_path {h : Hash} {cut P : MachineState → Prop}
    {s t : MachineState} {n : Nat} {qs : List Query}
    (live : LivePath image h s t n)
    (pref : Prefix image h cut s t n)
    (trace : TracePrefix h cut s t n qs) (done : P t) :
    ∃ o, FixedSegment image h P s (listBlocks qs) o := by
  induction live generalizing qs with
  | refl =>
    rw [trace.zero]
    exact ⟨0,.next done⟩
  | step go op run _ ih =>
    have off := pref.split.1
    have tail := (TracePrefix.ordinary (h := h) off op run).cancel trace
    obtain ⟨o,rest⟩ := ih ((Prefix.ordinary off op run).cancel pref) tail.2 done
    rw [tail.1]
    exact ⟨_,.steps (.step op run (.refl _)) rest⟩
  | hash go op mode valid _ ih =>
    have off := pref.split.1
    have tail := (TracePrefix.hash (h := h) off op mode valid).cancel trace
    obtain ⟨o,rest⟩ := ih ((Prefix.hash off op mode valid).cancel pref) tail.2 done
    rw [tail.1]
    exact ⟨o,.hash op mode valid rest⟩

#print axioms fixed_of_ordered_path

end
end Alias29.U2752.LogCap.Price
