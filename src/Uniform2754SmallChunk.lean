import Uniform2754SmallWitness
namespace Uniform2754.Small.Digits.Generator
open Short2755.Primary.RootGame.Alias29 Reentry Reentry.Paired.ChainHistory Reentry.ChainBins Reentry.ChainBins.Spill Contacts
open Packed.Dense
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000
def hintChunk (u b n x y z₀ height : ℕ) : List ℤ :=
  let h := Paths.cap b+1
  let L := h+1
  let ce := params u b .center
  let fr := params u b .free
  let tab := Paths.packed b
  let words := Array.ofFn (n:=289) fun i => (tab >>> (6936*i.val)) % 2^6936
  let cnt := fun (i j d e : ℕ) =>
    if i*j*d*e = 0 then 0 else
    (words[(d-1)+17*(e-1)]! >>> (24*((i-1)+17*(j-1)))) % 2^24
  let diff := fun p =>
    let g := fun (i j d e : ℕ) =>
      if i>h ∨ j>h ∨ d>h ∨ e>h then (0:ℤ) else (allBins p (Paths.radix b) (cnt i j d e) 12 : ℤ)
    fun y z w => Paths.δ (fun a => Paths.δ (fun c => Paths.δ (fun d => Paths.δ (g a c d) w) z) y) x
  let rows := (List.range height).map fun i =>
    let z := z₀+i
    (List.range L).map fun w =>
      let get := fun (ps : List (ℕ × ℕ × ℕ × ℕ)) => (ps.map fun (a,e,v,q) =>
        if h ≤ gate h x y z w v then
          cnt (axis h a e 0 x) (axis h a e 1 y) (axis h a e 2 z) (axis h a e 3 w) * q else 0).sum
      (diff 1 y z w, diff (2^264) y z w, get ce, get fr)
  let m := 5*min 4 n
  (List.range (m+1)).map fun i =>
    let t := if i=m then 0 else i/5
    let l := if i=m then 0 else 1
    let r := bundleRole .free (8*(i%5))
    let k := n-(t+l)
    (rows.flatten.map fun (p,q,a,d) => sparseCore k t l r p q a d).sum

end Uniform2754.Small.Digits.Generator
