import SignLogReturnReports2752
import SignLogTraceReplay2752

/-! docs/reduction/ReaderUpperAcross2752.md §4 (astra-w21-measure): a Selected run is also Selected
under any hash that agrees with the original one on the run's own queries. The path data, bound,
return point and hit do not mention the hash. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Uniform2752.Digest (Place)
set_option autoImplicit false

theorem selectedReplay {h g : Hash} {v t : MachineState} {l : Layer}
    {n : ℕ} {p q : Place} {a : Lower.Pairs} {qs : List Query}
    (sel : Selected h v l n p q t a qs) (eq : ∀ z ∈ qs, g z = h z) :
    Selected g v l n p q t a qs := by
  obtain ⟨⟨j,pre,trace,cap⟩,back,hit,pathData⟩ := sel
  obtain ⟨pre',trace'⟩ := Issue.replay pre trace eq
  exact ⟨⟨j,pre',trace',cap⟩,back,hit,pathData⟩

#print axioms selectedReplay
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
