import SignLogKeyRecovery2752
import SignLogStartupLeaves2752
import SignLogTargetMatch2752
import Uniform2752AskedFootprint

/-! Startup calls on the top tree and seed are admissible for every
restricted stage. See SignLogStartupGuards2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest (footprint)
open Alias29.Contest.SaltWire (seed)
open Alias29.U2752.Top (root cached scanFull scan_queries ScanQueries)
open Uniform2752.KeyTreeSep (QAll qall_bind qall_map footprint_of_qall)
open Uniform2752.Asked (calls calls_subset_footprint)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem scan_common : ScanQueries common :=
  ⟨fun _ _ _ => common_circuit 1 _ _ _ _ _ (Or.inr (Or.inl rfl)),
   fun _ _ _ => common_circuit 2 _ _ _ _ _ (Or.inr (Or.inr rfl))⟩

theorem root_common (sk : SecretKey) : QAll common (root scanFull sk) :=
  qall_bind _ _ _ (qall_leaves_common sk) fun _ =>
    qall_map _ _ _ (scan_queries scan_common _)

theorem cached_common (sk : SecretKey) : QAll common (cached scanFull sk) :=
  qall_bind _ _ _ (qall_leaves_common sk) fun _ =>
    qall_map _ _ _ (scan_queries scan_common _)

attribute [local irreducible] root

theorem root_calls_common (h : Hash) (sk : SecretKey) :
    ∀ q ∈ calls h (root scanFull sk), common q := by
  have transfer {α : Type} (p : OracleComp HashSpec α) (hp : QAll common p) :
      ∀ q ∈ calls h p, common q :=
    fun q hq => footprint_of_qall common p hp q (calls_subset_footprint h p q hq)
  exact transfer (root scanFull sk) (root_common sk)

#print axioms root_calls_common

variable {sk : SecretKey} {m : Message} {h : Hash} {v : MachineState}

theorem started_of_trace (s : MachineState)
    (trace : ∀ q ∈ calls h (startup sk m),
      q = seed s ∨ q ∈ calls h (root scanFull sk))
    (endAt : evalWithAnswerFn h (startup sk m) = v) : Started sk m h v := by
  refine ⟨?_,endAt⟩
  intro q hq
  rcases trace q hq with rfl | hroot
  · exact common_seed s
  · exact root_calls_common h sk q hroot

theorem started_of_footprint (s : MachineState)
    (trace : ∀ q ∈ calls h (startup sk m),
      q = seed s ∨ q ∈ footprint (liftM (root scanFull sk) : OracleComp World _))
    (endAt : evalWithAnswerFn h (startup sk m) = v) : Started sk m h v := by
  refine ⟨?_,endAt⟩
  intro q hq
  rcases trace q hq with rfl | hroot
  · exact common_seed s
  · exact footprint_of_qall common (root scanFull sk) (root_common sk) q hroot

#print axioms scan_common
#print axioms root_common
#print axioms cached_common
#print axioms started_of_trace
#print axioms started_of_footprint
end Alias29.U2752.SignerLog.Scan.TargetStages
