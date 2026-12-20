import Uniform2754HighSourceFees

/-!
Unnormalized weights of a pending Immediate pair. All three direction bits
are fair. A rebate removes the outer offset's fee exactly once.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
namespace PairPrice
set_option maxHeartbeats 1200000

/-- The signed lift from pendingChild, with previous target bit a, parent
index b, helper bit d and new target bit c. -/
def delta (a b d c : Bool) : ℤ :=
  1 - 4*a.toNat + 2*b.toNat + d.toNat - (c.toNat : ℤ)

theorem offsets (a c d e : Bool) :
    (delta a a d c).natAbs ≤ 2 ∧
    (delta a a d c = 0 ↔ c ≠ a ∧ d = a) ∧
    2 ≤ (delta a (!a) e c).natAbs ∧ (delta a (!a) e c).natAbs ≤ 4 := by
  revert a c d e
  decide +kernel

inductive Mode where
  | service
  | leave
  | join
deriving DecidableEq

def mode (a c d : Bool) :=
  if c = a then Mode.service else if d = a then Mode.join else Mode.leave

def charge (rebate a c d e : Bool) :=
  let x := delta a a d c
  let y := delta a (!a) e c
  (if x = 0 then 1 else priorFee x) * (if rebate then 1 else priorFee y)

def both (f : Bool → ℕ) := f false + f true

def ticks (rebate a : Bool) (out : Mode) :=
  both fun c => both fun d => both fun e =>
    if mode a c d = out then charge rebate a c d e else 0

/-- Divide by eight for the transition. The unreduced weights are 3, 3/4,
3/4. With a rebate they are 3/4, 1/4, 1/4. -/
theorem prices (a : Bool) :
    ticks false a .service = 24 ∧ ticks false a .leave = 6 ∧ ticks false a .join = 6 ∧
    ticks true a .service = 6 ∧ ticks true a .leave = 2 ∧ ticks true a .join = 2 := by
  revert a
  decide +kernel

#print axioms offsets
#print axioms prices
end PairPrice
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
