-- Compacted via eval% from generators/Uniform2754LateProductEndData.py.
import Uniform2754LateProductDotRaw
import Mathlib.Tactic.Eval

namespace Uniform2754.LateProduct
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

private def endHead : List (Nat × Nat) :=
  [(295, 0), (309, 295), (308, 604), (296, 912),
   (270, 1208), (232, 1478), (180, 1710), (135, 1890)]

private def endPieces : List (Nat × Bool × Nat × Nat × Nat) := [
  (19, false, 0, 0, 0),
  (26, false, 0, 296, 0),
  (32, false, 0, 605, 0),
  (38, false, 0, 913, 0),
  (45, false, 0, 1207, 0),
  (52, false, 0, 1477, 0),
  (45, false, 0, 1710, 0),
  (38, false, 0, 1891, 0),
  (26, false, 295, 0, 0),
  (32, false, 295, 296, 19),
  (39, false, 295, 605, 45),
  (45, false, 295, 913, 77),
  (51, false, 295, 1207, 115),
  (45, false, 295, 1477, 160),
  (39, false, 295, 1710, 212),
  (32, false, 295, 1891, 257),
  (32, false, 604, 0, 0),
  (39, false, 604, 296, 45),
  (45, false, 604, 605, 103),
  (51, false, 604, 913, 174),
  (45, false, 604, 1207, 257),
  (39, false, 604, 1477, 353),
  (32, false, 604, 1710, 450),
  (25, false, 604, 1891, 534),
  (39, false, 912, 0, 0),
  (45, false, 912, 296, 77),
  (51, false, 912, 605, 174),
  (45, false, 912, 913, 290),
  (39, false, 912, 1207, 424),
  (32, false, 912, 1477, 565),
  (26, false, 912, 1710, 701),
  (19, false, 912, 1891, 817),
  (45, false, 1208, 0, 0),
  (52, false, 1208, 296, 116),
  (45, false, 1208, 605, 258),
  (38, false, 1208, 913, 425),
  (32, false, 1208, 1207, 604),
  (26, false, 1208, 1477, 784),
  (19, false, 1208, 1710, 952),
  (13, false, 1208, 1891, 1094),
  (52, false, 1478, 0, 0),
  (45, false, 1478, 296, 161),
  (38, false, 1478, 605, 355),
  (32, false, 1478, 913, 567),
  (26, false, 1478, 1207, 784),
  (19, false, 1478, 1477, 996),
  (13, false, 1478, 1710, 1190),
  (7, false, 1478, 1891, 1351),
  (45, false, 1710, 0, 0),
  (38, false, 1710, 296, 213),
  (32, false, 1710, 605, 452),
  (26, false, 1710, 913, 702),
  (19, false, 1710, 1207, 951),
  (13, false, 1710, 1477, 1189),
  (7, false, 1710, 1710, 1402),
  (38, false, 1890, 0, 0),
  (32, false, 1890, 296, 258),
  (26, false, 1890, 605, 535),
  (19, false, 1890, 913, 817),
  (13, false, 1890, 1207, 1092),
  (7, false, 1890, 1477, 1349),
  (296, true, 2025, 0, 0),
  (309, true, 2025, 296, 296),
  (308, true, 2025, 605, 605),
  (294, true, 2025, 913, 913),
  (270, true, 2025, 1207, 1207),
  (233, true, 2025, 1477, 1477),
  (181, true, 2025, 1710, 1710),
  (134, true, 2025, 1891, 1891)
]

private def permNat (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if n < k + 1 then 0 else n * permNat (n - 1) k

private def endAmount (k e : Nat) (i o negative : Bool) (radix : Nat) : Nat :=
  endPieces.foldl (fun total (mass, top, x, y, z) =>
    let extra := !top && !negative
    if (top && negative) || ((i || extra) != o) then total
    else
      let a := (if top then 32400 else 0) + 32 * x + 8 * y * radix
      let b := 32 * y + 32400 * radix
      let order := 2 * ((if i then 1 else 0) + (if extra then 1 else 0))
      let payI := if i then 259200 * (32400 + a) else 2
      let payE := if extra then 259200 * (32400 + b) else 2
      let pay := payI * payE
      let scale := if o then 4 else 16
      let term := mass * scale * pay * permNat e order *
        (a + b) ^ (e - order) * ((if top then 16200 else 0) + 4 * z * radix) ^ k
      total + term) 0

private def endCoeff (c k e : Nat) (i o : Bool) : Nat :=
  if c == 0 then
    if i != o then 0
    else
      endHead.foldl (fun total (mass, m) =>
        let a := 32 * m + 32400
        let factor := if i then permNat e 2 * a ^ (e - 2) * 1024 * 2025 * (32400 + a)
                      else 64 * a ^ e
        total + mass * (8 * m) ^ k * factor) 0
  else
    let radix := 2 ^ 640
    let x := endAmount k e i o false radix
    let y := endAmount k e i o true radix
    (List.range 29).foldl (fun acc s =>
      let xs := (x >>> (640 * s)) % radix
      let ys := (y >>> (640 * s)) % radix
      acc + (xs - ys)) 0

private def endPacked (c : Nat) (i o : Bool) (e : Nat) : Nat :=
  (List.range (29 - e)).foldl (fun acc k => acc + (endCoeff c k e i o <<< (544 * k))) 0

private def chunkHTable : List (List Nat) := eval%
  [0, 1].flatMap fun c =>
    [false, true].flatMap fun i =>
      [false, true].map fun o =>
        (List.range 29).map (endPacked c i o)

def chunkH (c : Nat) (i o : Bool) : List Nat :=
  if c < 2 then
    chunkHTable.getD (4 * c + 2 * i.toNat + o.toNat) []
  else []

def fastH (c k e _l : Nat) (i o : Bool) :=
  ((chunkH c i o).getD e 0 >>> (544*k)) % (2^544)

end Uniform2754.LateProduct
