import Uniform2752InteriorBandCoreCheck

/-! One slice of a word-law table (J3Packed2752 section 2). `sliceRaw K P M c m` is the
16 group sums at index `(c, m)` of the grids in `Core.masks`, by the direct formula
`term`: the start word times `enter^c · arrive^m`, reduced modulo the width unless
`c + m = 0`. `sliceOut` runs the rest of `Core.masks` at `(c, m)`: the four pack
stages and, for every `h`, the field sum check and the ceiling divisions. -/

namespace Uniform2752InteriorBandMaskSlice
open Uniform2752InteriorBandCore Uniform2752InteriorBandValue
set_option autoImplicit false

def stride (K : Consts) (M : MaskIn) : Nat :=
  let forced := if M.force ≠ 0 then 1 else 0
  let count := if M.support ≠ 0 then K.small else 1
  Nat.log2 (M.n * (16 * M.n) ^ (M.k + count - 2 + forced) * 4 ^ (count - 1)) + 1

def term (width enter arrive start c m : Nat) : Nat :=
  if c + m = 0 then start else start * enter ^ c * arrive ^ m % width

def sliceRaw (K : Consts) (P : Profiles) (M : MaskIn) (c m : Nat) : List Nat :=
  let st := stride K M
  let width := 2 ^ (st * (M.after + 1))
  let word := fun (p : Nat × Nat) => p.1 + (p.2 <<< st)
  P.map fun group => group.foldl
    (fun s vm =>
      let v := vm.1
      let arrive := (List.range 4).foldl
        (fun s l => if M.support.testBit l then s + word (v.getD (l + 1) (0, 0)) else s) 0
      let start := vm.2 * (if M.force ≠ 0 then word (v.getD M.force (0, 0)) else 1)
      s + term width (word (v.getD 0 (0, 0))) arrive start c m)
    0

def sliceOut (K : Consts) (P : Profiles) (M : MaskIn) (c m : Nat) : Option (List (Nat × Nat)) :=
  let forced := if M.force ≠ 0 then 1 else 0
  let st := stride K M
  let raw := sliceRaw K P M c m
  let total := raw.getD 0 0
  match pack raw with
  | none => none
  | some direct =>
    let den := M.n * (16 * M.n) ^ (c + m + forced) * (2 * K.b) ^ m * fact m
    (List.range (min (c + m + forced) M.after + 1)).mapM fun h =>
      let fs := direct.map fun v => (v >>> (st * h)) % 2 ^ st
      if fs.foldl (· + ·) 0 = (total >>> (st * h)) % 2 ^ st then
        let z := fs.map fun t => cdiv (t * M.law) den
        some ((z.zipIdx).foldl (fun s p => s + (p.1 <<< (K.field * p.2))) 0, z.foldl (· + ·) 0)
      else none

end Uniform2752InteriorBandMaskSlice
