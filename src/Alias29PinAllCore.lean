import Alias29FastRows
namespace Alias29.FastEnd
open FastRows Alphabet
set_option linter.unusedVariables false
def axisCode (n i v : Nat) := 65536^(i*v) + 65536^(i*n)
def projectAll (b : Nat) := acc (fun j =>
 let a := _root_.Alias29.Alphabet.word (lookup b) j
 let n := cap b+1
 axisCode n 1 (digit a 0) * axisCode n 10 (digit a 1) *
    axisCode n 100 (digit a 2) * axisCode n 1000 (digit a 3)) (radix b)
def projChunk (b z w : Nat) :=
 (projectAll b >>> (1600*(z+10*w))) % (2^1600)
def fastMass (b x y z w : Nat) :=
 (projChunk b z w >>> (16*(x+10*y))) % 65536
end Alias29.FastEnd
