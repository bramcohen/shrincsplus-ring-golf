import Alias29CoverTiles

/-! The finite checker needs only the tile geometry. Its soundness proof in
`Uniform2754ChainLateProofGraph` additionally uses the counting and decoding lemmas. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def radix : Nat := 2^112

structure Node where
  l : Int
  r : Int
  keys : Nat
  price : Nat

def next (a : Node) (i : Nat) := (a.keys >>> (13*i)) % 8192
def child (h : Nat) (a : Node) (i : Nat) := R h i (tile h a.r i).2

def check (h : Nat) (f : Nat → Node) (j : Nat) : Bool :=
  let a := f j
  (List.range h).all (fun i =>
    if Cover.legal h a.l a.r i then
      let q := next a i
      decide (q < j ∧ (f q).l = a.r ∧ (f q).r = child h a i)
    else true) &&
  decide (a.price = (if a.r = size h then 1 else 0) + radix *
    ((List.range h).map (fun i => if Cover.legal h a.l a.r i then
      (f (next a i)).price % radix^30 else 0)).sum)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
