import PaidSignPaths
import HonestSaltHistory
import HonestSaltQueries
import SignAverageMoment
namespace Alias29.U2752.PaidSign
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry SignLoop
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint index pool hide
variable {S : Type} {fuel slots : Nat} {entry : MachineState} {D : Finset Query}
def initialPrice (p : PaidLoop S (BitVec 256)) (value : Nat → Nat → S → ℝ)
    (fuel slots : Nat) :=
 blockRate BUDGET_SIGN ^ p.setup * value fuel slots p.start
variable (s : Submission) (sk : SecretKey) (lost : OracleComp HashSpec Bool)
def queries : Finset Query :=
 Finset.univ.biUnion fun m : Message =>
  footprint (liftM (s.run .sign (sk,m)) : OracleComp World _) ∪
  footprint (liftM (CostBound.joint lost (s.run .sign (sk,m))) : OracleComp World _) ∪
  pool (initialState s .sign (sk,m))
attribute [irreducible] queries
structure Evidence (S : Type) where
 fuel : Nat
 slots : Nat
 len : fuel ≤ 2^64
 fits : slots < 2^64
 regs : Registers
 loop : Message → Hash → PaidLoop S (BitVec 256)
 safe : Message → Hash → S → Prop
 value : Message → Hash → Nat → Nat → S → ℝ
 paths : ∀ m h, let u := initialState s .sign (sk,m)
  Paths (s.image .sign) h u regs fuel slots (loop m (hide u h))
 valid : ∀ m h, let y := hide (initialState s .sign (sk,m)) h
  (loop m y).Bound fuel slots (safe m y) (value m y)
 initial : (𝔼 m, 𝔼 g : queries s sk lost → BitVec 256,
  let y := hide (initialState s .sign (sk,m)) (extend (queries s sk lost) ∅ g)
  initialPrice (loop m y) (value m y) fuel slots) ≤ (2 : ℝ)^16
namespace Evidence
variable {s sk lost} (e : Evidence s sk lost S)
include e in
end Evidence
end
end Alias29.U2752.PaidSign
