import PaidPrefixMoment
import PaidSignAverage
namespace Alias29.U2752.PaidSign
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry SignLoop
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint index pool hide
variable {S : Type}
def tableLoop (entry : MachineState) (D : Finset Query)
    (loop : Hash → PaidLoop S (BitVec 256)) (g : D → BitVec 256) :=
 loop (hide entry (extend D ∅ g))
variable (s : Submission) (sk : SecretKey) (lost : OracleComp HashSpec Bool)
structure PrefixEvidence (S : Type) where
 fuel : Nat
 slots : Nat
 len : fuel ≤ 2^64
 fits : slots < 2^64
 regs : Registers
 loop : Message → Hash → PaidLoop S (BitVec 256)
 access : Message → PaidLoop.Access S (queries s sk lost → BitVec 256)
 value : Message → Nat → Nat → S → ℝ
 paths : ∀ m h, let u := initialState s .sign (sk,m)
  Paths (s.image .sign) h u regs fuel slots (loop m (hide u h))
 start : ∀ m, let u := initialState s .sign (sk,m)
  (access m).Start (tableLoop u (queries s sk lost) (loop m)) fuel slots
 valid : ∀ m, let u := initialState s .sign (sk,m)
  (access m).Bound (tableLoop u (queries s sk lost) (loop m)) (value m)
 initial : (𝔼 m, 𝔼 g : queries s sk lost → BitVec 256,
  let u := initialState s .sign (sk,m)
  initialPrice (tableLoop u (queries s sk lost) (loop m) g) (value m) fuel slots) ≤ (2 : ℝ)^16
namespace PrefixEvidence
variable {s sk lost} (e : PrefixEvidence s sk lost S)
include e in
end PrefixEvidence
end
end Alias29.U2752.PaidSign
