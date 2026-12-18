import Uniform2754ChainWarmProofTraceLagHornerApply
namespace WarmCore.Intake.Light.Lag.Horner.Panel
open WarmCore.Token
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def pack (width : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack width f n + (f n <<< (n*width))

def bill (E : Cube) (j b h v c : Nat) :=
  let at0 := fun n => amount (E (j+b) b h) (v*(j+b+1)+n)
  if c < 6 then (if c ≤ j+b then at0 c else 0)
  else accumulate (fun n => if 6 ≤ n then at0 n else 0) (j+b+1)

def grouped (E : Cube) (j b h : Nat) :=
  pack 1472 (fun i => bill E j b h (i/7) (i%7)) 112

def priceBand (q cap k j b p m : Nat) (F E : Cube) (Z₁ Z₂ : Schedule) (slope : Bool) :=
  let f := fun n t => price F m k n t j
  accumulate (fun h =>
    let A := applyPrices q cap k b h p f Z₁
    let B := applyPrices q cap k b h p f Z₂
    let w := if slope then B-A else A
    w * grouped E j b h) (b+1)

def readBand (P v c : Nat) := (P >>> (1472*(v*7+c))) % (1 <<< 1472)

def totalBand (q cap k j b p m : Nat) (F E : Cube) (Z₁ Z₂ : Schedule) :=
  let f := fun n t => price F m k n t j
  accumulate (fun h =>
    let A := applyPrices q cap k b h p f Z₁
    let B := applyPrices q cap k b h p f Z₂
    (A+B) * accumulate (fun i => bill E j b h (i/7) (i%7)) 112) (b+1)
