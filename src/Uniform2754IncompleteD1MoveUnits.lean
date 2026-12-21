import Uniform2754IncompleteD1MoveCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

/-- One fixed denominator also covers pending pair activations. -/
def moveUnits (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) :=
  let x := updated t s m v
  let rate := if closing r t then price t (t == r.last) (x.active ++ x.retired) else unit
  v.weight * rate * 2^(128-v.shift)

theorem moveUnitsEq (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move)
    (cap : v.shift ≤ 128) :
    amount price r t s m v = (moveUnits price r t s m v : ℚ) / 2^176 := by
  let x := updated t s m v
  let rate := if closing r t then price t (t == r.last) (x.active ++ x.retired) else unit
  have eq : multiplier price r t s m v = (rate : ℚ) / 2^48 := by
    unfold multiplier rate x
    dsimp only
    split
    · rw [unit,Nat.cast_pow,Nat.cast_ofNat]
    · rw [unit,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]
  change amount price r t s m v = (↑(v.weight * rate * 2^(128-v.shift) : ℕ) : ℚ) / 2^176
  rw [amount,eq,div_mul_div_comm,←pow_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity),mul_assoc _ ((2:ℚ)^(128-v.shift)),
    ←pow_add,show 128-v.shift+(v.shift+48) = 176 by omega]

def survivorMoves (r : Row) (t : ℕ) (s : State) :=
  (List.range (if s.pending then 3 else 1)).flatMap (moves r t s s.center 1)

theorem survivorUnits (r : Row) (t : ℕ) (s : State) (hi : s.center ≤ 28) (f : State → ℚ) :
    closingValue r t f s s.center =
      ((survivorMoves r t s).map fun v =>
        (moveUnits rankPrice r t s s.marks v : ℚ) / 2^176 * f (target r t s s.marks v)).sum := by
  have h : closingValue r t f s s.center =
      ((survivorMoves r t s).map (reward rankPrice r t f s s.marks)).sum := by
    simp [closingValue,survivorMoves,sum_bind]
  rw [h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  obtain ⟨mode,_,mem⟩ := List.mem_flatMap.mp hv
  have cap := moveCap mem
  rw [reward,moveUnitsEq _ _ _ _ _ _ (by omega)]

#print axioms survivorUnits
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
