import Alias29Alphabet
import Mathlib.Tactic.Eval

namespace Alias29.U2752.Signer.Payload
set_option autoImplicit false
set_option maxRecDepth 30000

def pack (w : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun x a => x + (a <<< w)) 0

private def paths : Nat :=
  let rows : List (List Nat) :=
    [[16,16,32,128,128,512,512,124],
     [1,16,17,32,131,256,512,512,78],
     [8,32,32,120,128,512,512,90],
     [1,16,16,32,56,128,256,0],
     [256,512,512,128],
     [256,16,512,512,128],
     [256,16,16,512,512,128]]
  pack 256 (rows.map fun r => pack 16 r.reverse)

private def pairs : Nat :=
  let order := (List.range 25).flatMap fun i =>
    ((List.range i).map fun j => i + 256*j) ++
    ((List.range (i+1)).map fun j => j + 256*i)
  pack 16 (order.take 616)

private def alphabet : Nat :=
  Alias29.Alphabet.top + (Alias29.Alphabet.second <<< (8*510)) +
  (Alias29.Alphabet.middle <<< (8*1020)) + (Alias29.Alphabet.last <<< (8*3910)) +
  (Alias29.Alphabet.guard <<< (8*7960))

private def sizes : Nat :=
  let b := 87300939375
  let p := 255^6
  pack 64 [b*12896,p*16773,b,p,33546,5713*75723,75723,p*33546]

private def degrees : Nat :=
  pack 8 (List.replicate 4 7 ++ List.replicate 4 6 ++ List.replicate 24 8 ++
    List.replicate 12 7 ++ [11,13])

private def raw : Nat :=
  let lut := pack 32 ((List.range 5265).map fun i => 128*(i%39)+79872*(i/39))
  lut + (paths <<< (8*0x5300)) + (pairs <<< (8*0x5400)) + (alphabet <<< (8*0x6000)) +
    (sizes <<< (8*0x9c70)) + (degrees <<< (8*0x9d38))

def parts : List Nat := eval% ((List.range 160).map fun i =>
  (raw >>> (2048*i)) % 2^2048)

#print axioms pack
#print axioms parts
end Alias29.U2752.Signer.Payload
