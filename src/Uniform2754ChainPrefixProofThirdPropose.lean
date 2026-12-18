import Uniform2754ChainPrefixProofPropose
import Uniform2754ChainPrefixProofThird
namespace Proposal2754
open _root_.Alias29.PairLite _root_.Alias29.FastRows
set_option maxHeartbeats 200000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 500000

def line3 (X M e l R T : Nat) (i flag neg : Bool) (x y z : Nat) :=
  let w := (M >>> (16*(x+10*y+100*z+8000))) % 65536
  if w=0 then 0 else
  let cnt := Memo.countAt X
  let s := (if 8≤x then 16200 else 0) + (if 8≤y then 4*cnt x 8 8 8 else 0) + 2*cnt x y z 8*R
  let A := (if 8≤x then 32400 else 0) + 32*cnt x 8 8 8 + (if 8≤y then 16200 else 0) + 4*cnt 8 y z 8*R
  let B := (if 8≤y then 32400 else 0) + 32*cnt 8 y 8 8 + 8*cnt 8 8 z 8*R
  let D := 32*cnt 8 8 z 8 + 32400*R
  let bill := fun (a j : Bool) =>
    let sign := signAxis a (decide (x<8)) * signAxis j (decide (y<8))
    if ((i || a || j) != flag) || sign != (if neg then -1 else 1) then 0 else
    let k := (if i then 2 else 0)+(if a then 2 else 0)
    let h := if j then 2 else 0
    let ask := fun (m : Bool) (q : Nat) => if m then 259200*(32400+q) else 2
    e.descFactorial k*l.descFactorial h * ((A+B)^(e-k)*D^(l-h)) * ask i A * ask a B * ask j D
  let due := bill true true + bill true false + bill false true + bill false false
  if due=0 then 0 else w*(if flag then 2 else 8)*due*series (s*T) (28-(e+l))

elab "thirdProposal " en:num ln:num ix:num fx:num nx:num w:num : term => do
  let X := packed 8
  let M := _root_.Alias29.FastEnd.projectAll 8
  let charge := fun R T =>
    let f := line3 X M en.getNat ln.getNat R T (ix.getNat==1) (fx.getNat==1) (nx.getNat==1)
    acc (fun x => acc (fun y => acc (f x y) 8) 9) 9
  let base := charge 1 1 + 1
  return Lean.mkNatLit (if w.getNat=0 then base else charge base (base^29))
end Proposal2754
