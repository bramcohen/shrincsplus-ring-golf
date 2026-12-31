import PaidRetryMoment
import HonestSaltHistory
import SignLoopTermination
import VerificationFixedHash
namespace Alias29.U2752.PaidSign
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry SignLoop
set_option autoImplicit false
variable {im : Image} {h : Hash} {post final : MachineState → Prop}
 {s : MachineState} {b c : Nat}
def Piece (im : Image) (h : Hash) (post : MachineState → Prop) (s : MachineState)
    (b : Nat) : Prop := ∃ o, FixedSegment im h post s b o
abbrev Ready (S : Type) := Nat → Nat → S → MachineState → Prop
variable {S : Type} {r : Registers} {fuel slots finish : Nat} {ready : Ready S}
 {p : PaidLoop S (BitVec 256)} {entry : MachineState}
def after (ready : Ready S) (r : Registers) (s : MachineState) (n k : Nat)
    (d : Decision S) (t : MachineState) : Prop :=
 match d with
 | .issue => False
 | .skip x => ready n (k+1) x t ∧ r.advance s t false
 | .retry x => ready n k x t ∧ r.advance s t true
structure Attempts (im : Image) (h : Hash) (entry : MachineState) (r : Registers)
  (fuel slots : Nat) (p : PaidLoop S (BitVec 256)) (ready : Ready S) (finish : Nat) : Prop where
 exit : ∀ n ≤ fuel, ∀ k ≤ slots, n = 0 ∨ k = 0 → ∀ x u,
  ready n k x u → r.left slots n k u → Piece im h (fun _ => False) u finish
 step : ∀ n < fuel, ∀ k < slots, ∀ x u,
  ready (n+1) (k+1) x u → r.left slots (n+1) (k+1) u →
  let a := h (index entry h (fuel - (n+1)))
  Piece im h (after ready r u n k (p.visit n k x a)) u (p.charge n k x a)
attribute [local irreducible] index
def Paths (im : Image) (h : Hash) (entry : MachineState) (r : Registers)
    (fuel slots : Nat) (p : PaidLoop S (BitVec 256)) : Prop :=
 ∃ ready pre finish, pre + finish ≤ p.setup ∧
   Piece im h (fun t => ready fuel slots p.start t ∧ r.start fuel t) entry pre ∧
   Attempts im h entry r fuel slots p ready finish
end Alias29.U2752.PaidSign
