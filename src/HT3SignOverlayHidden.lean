import SignLiveHiddenIndex
import Uniform2752PaidBridge

/-! Statement and proofs; built by the lead before landing.

The overlay of a tape on the hidden hash agrees with the hash at every query outside the message family of the salt wire. -/
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

theorem overlay_hide_outside (s : MachineState) (h : Hash) (n : ℕ) (w : Fin (2^25) → BitVec 256)
    (q : Query) (hq : q ∉ Set.range (SaltWire.message s)) :
    overlay s (SaltWire.hide s h) n w q = h q := by
  unfold overlay
  split
  · rename_i ex
    exfalso
    obtain ⟨i, _, eq⟩ := ex
    apply hq
    rw [eq, SaltWire.index_hidden]
    unfold SaltWire.index
    rw [SaltWire.stream_index (fuel := 2^25) (by decide) s (h (SaltWire.seed s)) i]
    exact ⟨_, rfl⟩
  · exact (SaltWire.hidden s h).outside q hq

#print axioms overlay_hide_outside
end
end Uniform2752.GiveUp
