import Uniform2754LatePrefixFold
import Alias29Alphabet

/-! Integer rank price for the forward fold, with the target fixed for
all four dates. Repeated masks use one factor per eligible lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open _root_.Alias29.Alphabet

def wordCount (b : Nat) := if b < 2 then 255 else if b < 8 then 1445 else 2025

def alphabet (b : Nat) :=
  if b = 0 then top else if b = 1 then second else if b < 8 then middle else last

def choices (b : Nat) := (List.range (wordCount b)).map (word (alphabet b))

def below (b z mask : Nat) :=
  if mask = 0 then wordCount b else
  ((choices b).filter fun y => (List.range 4).all fun t =>
    !mask.testBit t || digit y t < digit z t).length

/-- Inclusion-exclusion over required dates. The low four bits of a mask
encode the dates within a single block. -/
def rankCount (b fail : Nat) (masks : List Nat) : Int :=
  let required := masks.foldl (· ||| ·) 0
  let subsets := (List.range 16).filter fun d =>
    (d &&& required) == d && (d &&& fail) == 0
  let cost (d : Nat) : Nat :=
    ((choices b).map fun z =>
      (masks.map fun m => below b z (m &&& (d ||| fail))).prod).sum
  (subsets.map fun d =>
    let size := ((List.range 4).filter (fun i => d.testBit i)).length
    (-1 : Int)^size * cost d).sum

def rankPrice (t : Nat) (last : Bool) (masks : List Nat) : Nat :=
  if masks.isEmpty then unit else
  let b := t/4
  let fail := if last then 2^(t%4) else 0
  ceilDiv ((rankCount b fail masks).toNat * unit) (wordCount b ^ (masks.length+1))

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
