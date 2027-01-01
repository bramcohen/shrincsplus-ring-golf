import Uniform2754SmallSeed
import Mathlib.Tactic.Eval
namespace Uniform2754.Small.Packed.Series

def deriveWord (n u b nextWord : Nat) : Nat :=
  let p := num u b
  let q := den u b
  let f := raw (hist low u b) (denominator u b) (get nextWord)
  (List.range (n+1)).foldr (fun k rest =>
    let N := n-k
    let x := word N (f k)
    let t := (List.range (N+1)).foldl (fun acc w =>
      let v := limb R0 ((1+4*R0)^w*((q+p*R0)^(N-w)*x)) N
      max acc (ceilDiv (v*100^w) (q^(N-w)*111^w))) 0
    t + (rest <<< 256)) 0

end Uniform2754.Small.Packed.Series
