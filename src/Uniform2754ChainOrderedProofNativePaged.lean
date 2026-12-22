import Uniform2754ChainOrderedProofNativeFrame
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open Lean
/-- A compact input vector. Each small group has its own kernel-checked certificate. -/
macro "pagedFine " s:ident width:num total:num code:num : term => do
  let stride := width.getNat
  let n := total.getNat
  if stride == 0 then Macro.throwError "expected a positive group size"
  let mut parts : Array Term := #[]
  let mut v := code.getNat
  for k in [:(n+stride-1)/stride] do
    let j := k*stride
    let len := min stride (n-j)
    let count := Syntax.mkNumLit (toString len)
    let value := Syntax.mkNumLit (toString (v % (1 <<< (26*len))))
    v := v >>> (26*len)
    parts := parts.push (← `(lastFine $s $count $value))
  if v != 0 then Macro.throwError "trailing keys"
  `([$parts,*])
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
