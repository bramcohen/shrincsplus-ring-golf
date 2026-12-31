import SignGatePaid

/-! Statement and proofs; built by the lead before landing.

A live scan has fewer than 26 failed answers in its history. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place pick)
set_option autoImplicit false

theorem Live.length_lt {entry s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
    {n k : Nat} {st : St} (l : Live entry h mark inv n k st s) : st.1.length < 26 := by
  have hs := l.slot
  have hl := l.length
  omega

#print axioms Live.length_lt
end Alias29.U2752.Signer.Scan
