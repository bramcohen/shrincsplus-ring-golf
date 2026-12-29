import SignLogPathCalls2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer Inputs resultPC)
open Uniform2752.Asked (calls)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Hash} {v s t : MachineState} {l : Layer} {qs rs : List Query}
    {i j k r target : ℕ} {pairs : Lower.Pairs} {base chosen : Place}

theorem TracePrefix.contains {cut : MachineState → Prop}
    (a : TracePrefix h cut s t i qs) (room : i ≤ k) :
    ∀ q ∈ qs, q ∈ queryTrace h (selfRunUntil image cut k s) := by
  intro q hq
  change q ∈ calls h (selfRunUntil image cut k s)
  rw [← Nat.sub_add_cancel room,a (k-i)]
  exact List.mem_append_left _ hq

theorem selected_trace
    (rep : TracePrefix h (stop l) (start v base target l) s i rs)
    (pick : TracePrefix h (stop l) (start v chosen target l) t j qs)
    (cover : ∀ q ∈ qs, q ∈ rs)
    (inputs : Inputs l r k pairs t) (pc : t.pc = resultPC l) (hit : t.getReg .x10 = 1)
    (repRoom : i ≤ CYCLE_LIMIT) (pickRoom : j ≤ CYCLE_LIMIT) :
    ∀ q ∈ queryTrace h (run v l target chosen), q ∈ queryTrace h (run v l target base) := by
  unfold run
  rw [through_result pick inputs pc hit pickRoom]
  exact fun q hq => rep.contains repRoom q (cover q hq)

end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
