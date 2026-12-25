import PaidPrefixMoment
import PaidSignAverage

/-!
# From prefix-weighted prices to the signing budget

Use the same table as `PaidSign.Evidence`. The loop sees the outside
hash with this message's salt family hidden. Its starting state and setup
charge both depend on that table. The proposed continuation value can
depend on the observed state but has no outside-hash argument.
-/

namespace Alias29.U2752.PaidSign
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry SignLoop
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint index pool hide

variable {S : Type}

/-- A single finite environment for every visit of this message.
`tape_expect` supplies the separate salt draws. -/
def tableLoop (entry : MachineState) (D : Finset Query)
    (loop : Hash → PaidLoop S (BitVec 256)) (g : D → BitVec 256) :=
  loop (hide entry (extend D ∅ g))

variable (s : Submission) (sk : SecretKey) (lost : OracleComp HashSpec Bool)

/-- Replace the fixed-hash price test by a prefix-weighted test on the
outside table. Local machine paths are still required on *every* hash,
including key failures. Setup must be observable before the first visit. -/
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

/-- At a fixed hash use the exact tape moment internally. Its one-step
equation is an equality, with no fixed-hash restriction on rates. -/
private theorem exact_bound (p : PaidLoop S (BitVec 256)) (n k : Nat) :
    p.Bound n k (fun _ => True) p.moment := by
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · intro j _ t _
    simp [PaidLoop.moment, PaidLoop.blocks]
  · intro i _ t _
    cases i <;> simp [PaidLoop.moment, PaidLoop.blocks]
  · intro i _ j _ t _ b
    cases p.visit i j t b <;> trivial
  · intro i _ j _ t _
    exact (p.split_moment i j t).symm.le

/-- The prefix estimate pays for the exact moments averaged over the
table. Reuse the original machine domination proof, salt split and
joint footprint without changing the table or any count. -/
def toEvidence : Evidence s sk lost S where
  fuel := e.fuel
  slots := e.slots
  len := e.len
  fits := e.fits
  regs := e.regs
  loop := e.loop
  safe := fun _ _ _ => True
  value := fun m y => (e.loop m y).moment
  paths := e.paths
  valid := fun _ _ => exact_bound _ _ _
  initial := by
    refine le_trans ?_ e.initial
    apply Finset.expect_le_expect
    intro m _
    exact (e.access m).initial _ (e.value m) (e.valid m) (e.start m)

include e in
/-- The same joint table and cutoff interface are available through
`e.toEvidence.average` and `e.toEvidence.covers_joint`. -/
theorem signing :
    s.budgetMoment sk .sign BUDGET_SIGN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER :=
  e.toEvidence.signing

#print axioms toEvidence
#print axioms signing
end PrefixEvidence
end
end Alias29.U2752.PaidSign
