import PaidSignPaths
import HonestSaltProbability
import SignAverageMoment

/-! Section 3.3. Turn local signing paths and one-draw price bounds into
the averaged signing model. The key event and direct signing run share
the same finite table. No environment is discarded on key failure. -/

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

/-- The hash passed to the model hides the entire message family.
Average the local price bounds over the outside environment, allowing
its setup cost to be correlated with its continuation budget. -/
theorem price_le (sub : pool entry ⊆ D) (len : fuel ≤ 2^64)
    (loop : Hash → PaidLoop S (BitVec 256)) (safe : Hash → S → Prop)
    (value : Hash → Nat → Nat → S → ℝ)
    (valid : ∀ h, let y := hide entry h
      (loop y).Bound fuel slots (safe y) (value y)) :
    (𝔼 g : D → BitVec 256, let h := extend D ∅ g
      blockRate BUDGET_SIGN ^ count entry h fuel slots (loop (hide entry h))) ≤
    𝔼 g : D → BitVec 256, let y := hide entry (extend D ∅ g)
      initialPrice (loop y) (value y) fuel slots := by
  let f (y : Hash) (tape : Fin fuel → BitVec 256) :=
    blockRate BUDGET_SIGN ^ ((loop y).setup + (loop y).blocks fuel slots (loop y).start tape)
  refine (tape_expect sub len f).trans_le ?_
  apply Finset.expect_le_expect
  intro g _
  have b := valid (extend D ∅ g)
  simp only [f, pow_add, ← Finset.mul_expect, initialPrice]
  exact mul_le_mul_of_nonneg_left (b.le _ _ le_rfl le_rfl _ b.init)
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _)

variable (s : Submission) (sk : SecretKey) (lost : OracleComp HashSpec Bool)

/-- One common table for all messages at this key. Include the joint
footprint for the failure calculation as well as every salt address. -/
def queries : Finset Query :=
  Finset.univ.biUnion fun m : Message =>
    footprint (liftM (s.run .sign (sk,m)) : OracleComp World _) ∪
    footprint (liftM (CostBound.joint lost (s.run .sign (sk,m))) : OracleComp World _) ∪
    pool (initialState s .sign (sk,m))

theorem includes (m : Message) :
    footprint (liftM (s.run .sign (sk,m)) : OracleComp World _) ⊆ queries s sk lost ∧
    footprint (liftM (CostBound.joint lost (s.run .sign (sk,m))) : OracleComp World _) ⊆
      queries s sk lost ∧
    pool (initialState s .sign (sk,m)) ⊆ queries s sk lost := by
  have all := Finset.subset_biUnion_of_mem (s := Finset.univ)
    (fun m : Message =>
      footprint (liftM (s.run .sign (sk,m)) : OracleComp World _) ∪
      footprint (liftM (CostBound.joint lost (s.run .sign (sk,m))) : OracleComp World _) ∪
      pool (initialState s .sign (sk,m))) (Finset.mem_univ m)
  exact ⟨Finset.subset_union_left.trans (Finset.subset_union_left.trans all),
    Finset.subset_union_right.trans (Finset.subset_union_left.trans all),
    Finset.subset_union_right.trans all⟩

-- Keep the union over 2^256 messages opaque during conversion of
-- `average.queries` in downstream applications. Use `includes` above.
attribute [irreducible] queries

/-- Each actual hash needs local paths. The paid loop can use the
outside hash at setup and store earlier salt answers in its state.
Only the initial prices have to fit on average across messages. -/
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

/-- The model count includes the reserve for exhaustion even if the
machine halted early. Every charge comes from a local segment. -/
def average : AverageSign (fun m => s.run .sign (sk,m)) where
  queries := queries s sk lost
  covers m := (includes s sk lost m).1
  count x :=
    let u := initialState s .sign (sk,x.1)
    let h := extend (queries s sk lost) ∅ x.2
    count u h e.fuel e.slots (e.loop x.1 (hide u h))
  dominates m g := (e.paths m (extend (queries s sk lost) ∅ g)).run e.fits
  moment := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine le_trans ?_ e.initial
    exact Finset.expect_le_expect fun m _ =>
      price_le (includes s sk lost m).2.2 e.len (e.loop m) (e.safe m) (e.value m) (e.valid m)

theorem covers_joint (m : Message) :
    footprint (liftM (CostBound.joint lost (s.run .sign (sk,m))) : OracleComp World _) ⊆
      e.average.queries := (includes s sk lost m).2.1

include e in
theorem signing :
    s.budgetMoment sk .sign BUDGET_SIGN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER :=
  (s.signMoment_le_direct sk).trans e.average.direct

#print axioms price_le
#print axioms includes
#print axioms average
#print axioms covers_joint
#print axioms signing
end Evidence
end
end Alias29.U2752.PaidSign
