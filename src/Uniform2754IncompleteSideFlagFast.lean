import Uniform2754IncompleteSideFlagLane
namespace Uniform2754.SideEval.Wide.Four
open Alias29.Radix
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def first (n : ℕ) := ones 512 n * ((2^128-1)*(1+2^256))
def second (n : ℕ) := ones 512 n * (2^256-1)

theorem firstEq (n : ℕ) : first n = laneMask 128 4 n (free 1) := by
  unfold first laneMask
  exact congrArg (ones 512 n * ·)
    (by decide +kernel : (2^128-1)*(1+2^256) =
      vec 128 4 (fun k => if free 1 k then 2^128-1 else 0))

theorem secondEq (n : ℕ) : second n = laneMask 128 4 n (free 2) := by
  unfold second laneMask
  exact congrArg (ones 512 n * ·)
    (by decide +kernel : 2^256-1 =
      vec 128 4 (fun k => if free 2 k then 2^128-1 else 0))

namespace Spec
variable (s : Spec)

def marked (b z : ℕ) :=
  let x := b / 2
  let d := min x (1024-x)
  let den := s.p * max 24 (2^(1+Nat.log2 (2*d+1)))
  let a := ((1000 <<< 17)+den-1)/den
  if d < 512 then
    if x < 512 then Nat.mul a (Nat.shiftLeft (Nat.land z (first s.n)) 128)
    else Nat.mul a (Nat.shiftLeft (Nat.land z (second s.n)) 256)
  else 0

theorem markedEq (b z : ℕ) :
    (if (decode b).1 = 10 then Nat.add (Nat.shiftLeft z 17) (s.marked b z)
      else Nat.shiftLeft z 17) =
      liftPrice (direction b) s.n (s.multiplier b) z := by
  unfold liftPrice marked move direction multiplier
  dsimp only
  rw [firstEq,secondEq]
  by_cases h : (decode b).1 = 10
  · by_cases d : min (b/2) (1024-b/2) < 512
    · simp only [h,d,if_pos,true_and]
      split <;> rfl
    simp only [h,if_pos,d,if_false,and_false,zero_mul]
    rfl
  simp only [h,if_false,false_and,zero_mul]
  rfl

def fast (b v : ℕ) :=
  let j := (decode b).1
  if j < s.age then 0 else
    let z := Nat.add (Nat.mul s.fixed v) (Nat.shiftLeft (s.batch.weighted v j) 12)
    let o := ones 128 ((s.n-b)*4)
    let u := if j = 10 then Nat.add (Nat.shiftLeft z 17) (s.marked b z) else Nat.shiftLeft z 17
    Nat.land (Nat.shiftRight (Nat.add u (o * (2^40-1))) 40) (o * (2^88-1))

theorem fastEq : s.fast = s.cost := by
  funext b v
  unfold fast cost
  dsimp only
  rw [markedEq]
  have shift (x : ℕ) : Nat.shiftLeft x 12 = 4096*x := by
    change x <<< 12 = _
    rw [Nat.shiftLeft_eq,mul_comm]
  rw [shift]
  rfl

#print axioms fastEq
end Spec
end Uniform2754.SideEval.Wide.Four
