import SignGatePaid

/-! Statement and proofs; built by the lead before landing.

Storing the current answer in the paid tape keeps the tape in agreement with the history at every
earlier index. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place pick)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 650000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k : Nat} {st : St}

theorem Live.updated_tape (l : Live entry h mark inv (n+1) (k+1) st s) :
    ∀ j : Fin (2^25), j.val < 2^25 - n →
      Function.update st.2 (Refresh.pos (2^25) n) (h (SaltWire.index entry h (2^25 - (n+1)))) j
        = h (SaltWire.index entry h j.val) := by
  have upper := l.fuel.2
  intro j hj
  by_cases same : j = Refresh.pos (2^25) n
  · rw [same, Function.update_self]
    rfl
  · rw [Function.update_of_ne same]
    have ne : j.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
    exact l.tape j (by omega)

#print axioms Live.updated_tape
end Alias29.U2752.Signer.Scan
