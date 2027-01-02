import Top2752Retained
import Alias29SrSpec
import Uniform2752AskedReads
import Uniform2752DigestLayout

/-!
# The ideal HT3 opening of one 2,752 visit (item (b), first piece)

Statement. The HT3 part of a paid visit at place `p` makes no hash call: all 412 HT3 leaves keep
their marks (docs/SignerImage2752Run.md, "Retained marks": "There are no additional HASH calls to
recover the selected chain"), and the sibling path is read from the list pointers of the heap
(docs/HypertreeImage2752.md, "A list entry occupies 32 bytes ... The pointers allow the signing
program to recover any selected sibling path").

* `OpenScan`: a `Top.Scan` whose result also carries the chosen top subtrees as `Sr.VT` values
  (`chosen`), with `pair_chosen`: the selected pair is their two values. The scan itself stays
  abstract, as in `Top2752Retained`; no first-pass or recovery model is used.
* `tipOf i`: the heap tip of HT3 leaf `i` (heap from one; tips 512–823 are leaves 0–311, tips
  412–511 are leaves 312–411, HypertreeImage2752.md "Computation"). `route i`: the top child
  (`true` = right) and the route below it, top first, from the binary digits of `tipOf i`.
* `open3 S t p`: for `p.2.2.2 < 412` (the HT3 coordinate of the place, as in `Digest.excludes`), the
  `Opened` record: leaf index, the leaf's marks, the siblings lowest first and the leaf nonce
  (`Sr.VT.path` in the chosen top child), and the opposite top child. `none` otherwise.
* `disclose3 lf ds`: the disclosed mark of chain `c` at digit `d` is step `width c − 1 − d`
  (Run doc, "On disclosure the signer reads step width − 1 − digit").
* `open3M`, `disclose3M`: the same as `OracleComp` programs (`pure`).

Sanity lemmas (the cost side): `open3M_calls`, `disclose3M_calls`: for every hash the programs
make no call (`Asked.calls h _ = []`), matching the zero-compression claim of the Run doc. No
machine `Piece` for the HT3 opening is on main, so there is no Piece decision to compare with.
`route_length`: the route has 8 bits below the top child for leaves `i < 312` and 7 for
`312 ≤ i < 412` (tips at depth 9 and 8).

BLOCKED (not written): the offer scans of HT2, HT1 and HT0. They run the same shared
`tree(layer, callback)` search as the HT3 passes, whose model is held (the planned `Top2752Scan` /
`Top2752Recovery`); the 2,752 order differs from `Alias29SrSpec` (HypertreeImage2752.md), so an
`Sr.fullUP` adaptation would not have the image's call order. They wait for that model.

Not fixed here: how the leaf sibling (`Opened.siblings.head`) becomes the desired carry of the HT2
root offers (Run doc step 3); it stays with the consumer.
-/

namespace Uniform2752.Visit.HT3
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Alias29.U2752.Top (Scan Top2752 Leaf width)
set_option autoImplicit false

/-- A scan whose result carries the chosen top subtrees. -/
structure OpenScan extends Scan where
  chosen : Out → VT × VT
  pair_chosen : ∀ o, pair o = ((chosen o).1.val, (chosen o).2.val)

/-- The heap tip of HT3 leaf `i`. -/
def tipOf (i : Nat) : Nat := if i < 312 then 512 + i else i + 100

/-- Binary digits of `t` below its leading one, most significant first. -/
def bitsBelow (t : Nat) : List Bool :=
  (List.range (Nat.log2 t)).reverse.map fun j => t.testBit j

/-- The top child (`true` = right) and the route below it, top first. -/
def route (i : Nat) : Bool × List Bool :=
  let bs := bitsBelow (tipOf i)
  (bs.headD false, bs.tail)

/-- What the HT3 opening yields at a place. -/
structure Opened where
  index : Nat
  leaf : Leaf
  siblings : List Node
  nonce : Nat
  other : Node

/-- The HT3 opening of place `p` from the retained top `t`. -/
def open3 (S : OpenScan) (t : Top2752 S.toScan) (p : Uniform2752.Digest.Place) : Option Opened :=
  let i := p.2.2.2.val
  if i < 412 then
    let (b, bs) := route i
    let c := S.chosen t.out
    let v := if b then c.2 else c.1
    let w := if b then c.1 else c.2
    let pth := v.path bs
    some ⟨i, t.leaves.getD i [], pth.1, pth.2, w.val⟩
  else none

/-- The disclosed marks: step `width c − 1 − d` of chain `c`. -/
def disclose3 (lf : Leaf) (ds : List Nat) : List Node :=
  (List.range lf.length).zipWith (fun c d => (lf.getD c []).getD (width c - 1 - d) 0) ds

def open3M (S : OpenScan) (t : Top2752 S.toScan) (p : Uniform2752.Digest.Place) :
    OracleComp HashSpec (Option Opened) := pure (open3 S t p)

def disclose3M (lf : Leaf) (ds : List Nat) : OracleComp HashSpec (List Node) :=
  pure (disclose3 lf ds)

theorem open3M_calls (S : OpenScan) (t : Top2752 S.toScan) (p : Uniform2752.Digest.Place)
    (h : Hash) : Uniform2752.Asked.calls h (open3M S t p) = [] := rfl

theorem disclose3M_calls (lf : Leaf) (ds : List Nat) (h : Hash) :
    Uniform2752.Asked.calls h (disclose3M lf ds) = [] := rfl

theorem open3_none (S : OpenScan) (t : Top2752 S.toScan) (p : Uniform2752.Digest.Place)
    (hp : 412 ≤ p.2.2.2.val) : open3 S t p = none := by
  unfold open3; simp [show ¬ p.2.2.2.val < 412 by omega]

theorem open3_index (S : OpenScan) (t : Top2752 S.toScan) (p : Uniform2752.Digest.Place)
    {o : Opened} (e : open3 S t p = some o) : o.index = p.2.2.2.val ∧ o.index < 412 ∧
      o.leaf = t.leaves.getD p.2.2.2.val [] := by
  by_cases hi : p.2.2.2.val < 412
  · simp only [open3, hi, if_true, Option.some.injEq] at e
    subst e
    exact ⟨rfl, hi, rfl⟩
  · simp only [open3, hi, if_false, reduceCtorEq] at e

theorem route_length (i : Nat) (hi : i < 412) :
    (route i).2.length = if i < 312 then 8 else 7 := by
  unfold route bitsBelow tipOf
  by_cases h : i < 312
  · simp only [h, if_true, List.length_tail, List.length_map, List.length_reverse,
      List.length_range]
    have : Nat.log2 (512 + i) = 9 := by
      rw [Nat.log2_eq_iff (by omega)]; exact ⟨by norm_num, by norm_num; omega⟩
    omega
  · simp only [h, if_false, List.length_tail, List.length_map, List.length_reverse,
      List.length_range]
    have : Nat.log2 (i + 100) = 8 := by
      rw [Nat.log2_eq_iff (by omega)]; exact ⟨by norm_num; omega, by norm_num; omega⟩
    omega

set_option maxRecDepth 100000 in
/-- The top child is the right one exactly for the leaves the digest gate reads through the
left token (`markFor`): leaf `i < 256` sits under the left top child. -/
theorem route_top (i : Nat) (hi : i < 412) : (route i).1 = !decide (i < 256) := by
  have key : ∀ j : Fin 412, (route j.val).1 = !decide (j.val < 256) := by decide +kernel
  exact key ⟨i, hi⟩

end Uniform2752.Visit.HT3
