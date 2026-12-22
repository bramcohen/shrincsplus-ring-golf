import Uniform2754ChainFootprintSplitCore

/-! Construct candidates by scanning a cumulative histogram in memory.
    Only the resulting integers appear in the certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Split
open _root_.Alias29
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

abbrev Source := Array ℕ × List Quad

def probe (b e l R T L : ℕ) (i a c r o v : Bool) (src : Source) :=
  let h := seats i + seats a
  let j := seats c + seats r
  if e<h || l<j then 0 else
  let cnt := fun x y z w => src.1.getD (x+10*y+100*z+1000*w) 0
  let f := PairLite.fall e h * PairLite.fall l j
  (src.2.foldl (fun (acc : ℤ) p =>
    let (m,x,y,z,w) := p
    let sign := PairLite.calcOrient b (first a c r o) x y z w
    if sign=0 then acc else
    let A := Proposal.offer0 b v R cnt x y z w
    let B := Proposal.offer1 b v R cnt x y z w
    let C := Proposal.offer2 b v R cnt x y z w
    let D := Proposal.offer3 b v R cnt x y z w
    let P := PairLite.reserve i false b A * PairLite.reserve a false b B *
      PairLite.reserve c false b C * PairLite.reserve r false b D
    let z₀ := f * (A+B)^(e-h) * (C+D)^(l-j) * P
    if z₀ = 0 then acc else
    acc + m*sign*(z₀ * geom (T * Proposal.center b R cnt x y z w) L : ℕ)) 0).toNat

def compute (b e l R T L : ℕ) (i o : Bool) (tag : ℕ) (src : Source) :=
  eight fun a c r =>
    let g := fun v => probe b e l R T L i a c r o v src
    if i || a || c || r then (if tag=2 then g false else 0)
    else if tag=0 then 4*g true else if tag=1 then 2*(g false-g true) else 0

def candidate (N b e l : ℕ) (o : Bool) : Line :=
  let src := Proposal.tables b
  let L := N-(e+l)
  let one := fun (i : Bool) (t : ℕ) =>
    let R := compute b e l 1 1 L i o t src + 1
    (R,compute b e l R (R^(L+e+l+1)) L i o t src)
  (one false 0, one false 1, one false 2, one true 2)

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Split
