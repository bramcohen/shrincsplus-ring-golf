import Uniform2754LatePrefixPairPrice
import Uniform2754LatePrefixFold
import Mathlib.Tactic.Ring

/-! Average the three fresh bits before charging a continuation. The
continuation may depend on service, departure or joining, but the identity
holds for either value of the previous target bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open PairPrice

def pairMode (a c d : Bool) : ℕ :=
  match mode a c d with
  | .service => 0
  | .leave => 1
  | .join => 2

def modeWeight (pending rebate : Bool) (m : ℕ) : ℕ :=
  if pending then
    if m == 0 then (if rebate then 3 else 12) else (if rebate then 1 else 3)
  else 4

def sumBits (f : Bool → ℚ) := f false + f true

theorem pair_average (a rebate : Bool) (f : ℕ → ℚ) :
    (sumBits fun c => sumBits fun d => sumBits fun e =>
      (charge rebate a c d e : ℚ) * f (pairMode a c d)) / 8 =
      ((List.range 3).map fun m => (modeWeight true rebate m : ℚ) / 4 * f m).sum := by
  have range : List.range 3 = [0,1,2] := by decide
  rw [range]
  cases a <;> cases rebate <;>
    norm_num [sumBits,charge,delta,pairMode,mode,priorFee,modeWeight] <;> ring

theorem pending_join (a c d : Bool) :
    pairMode a c d = 2 ↔ delta a a d c = 0 := by
  revert a c d
  decide +kernel

theorem pending_service (a c d : Bool) :
    pairMode a c d = 0 ↔ c = a := by
  revert a c d
  decide +kernel

/-- A pending rebate applies only to the outer release. -/
theorem pair_fees (a c d e : Bool) :
    charge false a c d e = charge true a c d e * priorFee (delta a (!a) e c) := by
  simp [charge]

#print axioms pair_average
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
