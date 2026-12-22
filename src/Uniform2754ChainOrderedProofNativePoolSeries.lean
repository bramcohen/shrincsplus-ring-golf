import Uniform2754ChainOrderedProofNativePoolSlices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Lean
/-- Pack in small batches and check each of the generated batches in the kernel. -/
macro "poolSeries " h:ident id:ident size:num stride:num : command => do
  let n := size.getNat
  let step := stride.getNat
  if step == 0 then Macro.throwError "stride must be positive"
  let total := (n+1)^2
  let mut prev := mkIdent (id.getId.appendAfter "0")
  let mut defs := #[← `(command| def $prev := Slice.zero $h)]
  let mut j := 0
  for _ in [:total] do
    if j ≥ total then break
    let start := j
    j := min total (j+step)
    for _ in [:n+1] do
      if j ≥ total || j/(n+1) + j%(n+1) ≤ n then break
      j := j+1
    let dest := mkIdent (id.getId.appendAfter (toString j))
    let ct := Syntax.mkNumLit (toString (j-start))
    defs := defs.push (← `(command| def $dest := sliceNext $prev $ct))
    prev := dest
  defs := defs.push (← `(command| def $id := Slice.close $prev))
  return ⟨mkNullNode (defs.map TSyntax.raw)⟩
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
