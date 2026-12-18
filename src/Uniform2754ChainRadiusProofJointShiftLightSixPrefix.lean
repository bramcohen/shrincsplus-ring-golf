import Uniform2754ChainRadiusProofJointShiftLightSixMass
import Uniform2754ChainRadiusProofJointShiftLight
namespace WarmCore.Intake.Light.RadiusSmall
open AgeWords
set_option maxHeartbeats 130000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 250000

def foldFour (q k : Nat) (f : Nat → Nat → Nat → Nat → Nat) :=
  countSum (fun x =>
    countSum (fun y =>
      countSum (fun a =>
        countSum (fun b => f x y a b) (min y 1+1)) (min x 1+1))
      (q-k-x+1)) (q-k+1)

def encodeAges (f : Nat → Nat → Nat) (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f z 0 % (2^192) + 2^192*(f z 1 % (2^192) + 2^192*encodeAges f (z+1) n)

def coefficients (q unit extra : Nat) (f : PopulationQ6) (k x y a b : Nat) :=
  let z := q-k-x-y
  let m := 198 + 14*(z+y)
  AgeWords.packed q m unit extra z y b (encodeAges (fun c t => f k x y c a b t) 0 (z+1))

def entry (q unit extra : Nat) (f : PopulationQ6) (k n e : Nat) :=
  foldFour q k fun x y a b =>
    if k+x+n ≤ q then
      AgeWords.read (198 + 14*(q-k-x-y+y)) (e+(q+1)*(n-e)) (coefficients q unit extra f k x y a b)
    else 0

def cellIndex (k n e : Nat) :=
  (k*(k*k+191-24*k))/6 + (n*(n+1))/2 + e

def target (word k n e : Nat) :=
  let x := AgeWords.read 40 (cellIndex k n e) word
  (x % 2^30) <<< (x >>> 30)

def check (q unit extra : Nat) (f : PopulationQ6) (word : Nat) :=
  (List.range (q+1)).all fun k =>
    (List.range (q-k+1)).all fun n =>
      (List.range (n+1)).all fun e =>
        decide (entry q unit extra f k n e ≤ target word k n e)

def before (S : Setup) (j : Nat) : PopulationQ6 :=
  fun k x y z a b c => S.state j k x y z a b c + S.old j k
end WarmCore.Intake.Light.RadiusSmall
