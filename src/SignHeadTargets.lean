import SignHeadValues
import Uniform2752ScreenCensus

/-! Statement and proofs; built by the lead before landing.

The word at `0x18f0` right after each handoff is the remainder of the signer's label modulo the
divisor of that layer, in wire order: the ring state after layer 0, the states `call0` and `call1`
after layers 1 and 2, and the state `call2` after the top walk for layer 3. The divisors are the
verifier's carry counts, so the word is the remainder by `newCT`. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {d s : MachineState} {p : Place} {pr : Prior p d s}

/-- The state right after the handoff of wire layer `i`. -/
def targetState (pr : Prior p d s) (i : Fin 4) : MachineState :=
  match i.val with
  | 0 => pr.ring
  | 1 => pr.call0
  | 2 => pr.call1
  | _ => pr.call2

theorem target_value (w : HeadTrail pr) (i : Fin 4) :
    (targetState pr i).getMem 0x18f0 = HT3.word (labels pr i % divisor i) := by
  refine four (P := fun j : Fin 4 =>
    (targetState pr j).getMem 0x18f0 = HT3.word (labels pr j % divisor j)) ?_ ?_ ?_ ?_ i
  · exact w.zero.after.target
  · exact w.one.after.target
  · exact w.two.after.target
  · exact pr.top.target

private theorem target_divisor (i : Fin 4) :
    divisor i = Uniform2752.CountScreen.newCT i.val :=
  four (P := fun j : Fin 4 => divisor j = Uniform2752.CountScreen.newCT j.val)
    (by decide) (by decide) (by decide) (by decide) i

theorem target_newCT (w : HeadTrail pr) (i : Fin 4) :
    (targetState pr i).getMem 0x18f0 =
      BitVec.ofNat 64 (labels pr i % Uniform2752.CountScreen.newCT i.val) := by
  rw [← target_divisor i]
  exact target_value w i

#print axioms target_value
#print axioms target_newCT
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
