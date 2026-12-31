import SignGateHash
import SignGateTarget
import Uniform2752PaidBridge
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Mark Place pick)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 650000
attribute [local irreducible] SaltWire.index SaltWire.hide
abbrev Invariant := Loop.History Place → ({p : Word // Outside p} → Word) → Prop
variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
 {n k : Nat} {st : St}
variable {Out : Type} {m : Message} {T : Tariff}
 {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
end Alias29.U2752.Signer.Scan
