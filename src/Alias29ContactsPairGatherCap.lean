import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 50000000
set_option maxRecDepth 15000

def limit (u b k e l : Nat) (i : Bool) :=
  let n := fun a => if a then l else e
  let f := fun a c r =>
    let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
    8*(freeAt u b k n false 1 m + freeAt u b k n true 1 m)
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

def allUp (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | m+1 => allUp f m && f (m+1)

def small (u b : Nat) :=
  allUp (fun k => allUp (fun e => allUp (fun l =>
    decide (limit u b k e l true<2^160 ∧ limit u b k e l false<2^160))
    (6-k-e)) (6-k)) 6

theorem limited00 : small 16 0=true := by decide +kernel
theorem limited10 : small 16 1=true := by decide +kernel
theorem limited20 : small 32 1=true := by decide +kernel
theorem limited30 : small 64 1=true := by decide +kernel
theorem limited40 : small 16 2=true := by decide +kernel
theorem limited50 : small 16 9=true := by decide +kernel
#print axioms limited50
end Alias29.PairLite
