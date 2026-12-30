import Uniform2752InteriorBandCore

/-! The packed block operator of J3Packed2752 sections 3 and 4 (`packed` in
docs/reduction/scripts/J3Packed2752.py), for timing. Law rows are spread from the
word-law tables at base `B = 2^896`, 16 lanes per exit `h`; the core part cuts the
exit groups at the caps, splits each exit group over the four charge bits, and the
tail part evaluates the per-shard tail rows by Horner at `p = max 0 (max sites - U C)`.
The result is dense: `out[c][min h l]` holds the six fields (core all/old, tail by tag). -/

namespace Uniform2752InteriorBandPacked
open Uniform2752InteriorBandCore Uniform2752InteriorBandValue
set_option autoImplicit false

def W : Nat := 896
def S : Nat := 16 * W
def COST : Nat := 2 ^ 88
def UU : Nat := 32
def RMASK : Nat := 2 ^ 431 - 1
def SC : Nat := 3963617280

/-- The law row of a table at `(c, j)` and the largest field sum over `h`. -/
def law (after : Nat) (T : MaskTab) (c j : Nat) : Nat × Nat :=
  (List.range (after + 1)).foldl (fun (acc : Nat × Nat) h =>
    let p := T.get c h j
    let row := (List.range 16).foldl (fun r i => r + (((p.1 >>> (431 * i)) % 2 ^ 431) <<< (S * h + W * i))) 0
    (acc.1 + row, max acc.2 p.2)) (0, 0)

/-- Keep the exit groups from `top - limit` up. -/
def cut (v width top limit : Nat) : Nat :=
  let n := top - limit
  (v >>> (width * n)) <<< (width * n)

def excluding (fee maximum count : Nat) : Nat :=
  if maximum = 0 then 0 else cdiv (fee * (maximum - UU * count)) maximum

/-- One exit group over the four charge bits (`split`). -/
def split (v : Nat) (fees : List Nat) (rel : Int) (free : Nat) (last : Bool) : Nat × Nat :=
  let quiet := if 0 ≤ rel ∧ rel < 4 then 2 ^ rel.toNat else 0
  let clean := ((v >>> (W * quiet)) % 2 ^ W) <<< 352
  let v := [3, 2, 1, 0].foldl (fun v i =>
    let t := W * 2 ^ i
    let a := v % 2 ^ t
    let b := v >>> t
    if (i : Int) = rel then b <<< 88
    else (a <<< 88) + b * (if free = 2 ^ i then COST else fees.getD i 0)) v
  if last then (v, 0) else (clean, v - clean)

/-- The inputs of one operator: the book's entering and exit limits `k`, `l` and
exit count `after`, the sites and support, the caps, the four slots as
(fee, maximum), `rel`, `last`, the forced day (encoded) and the free bit, the
tables by encoded day, and the tail rows of the shard by clipped entering index. -/
structure Op where
  k : Nat
  l : Nat
  after : Nat
  book0 : Bool
  sites : List Nat
  hi : Nat
  lo : Nat
  slots : List (Nat × Nat)
  rel : Int
  last : Bool
  force : Nat
  free : Nat
  tabs : List MaskTab
  tail : List (List (Nat × Nat))

def support (sites : List Nat) : Nat :=
  sites.zipIdx.foldl (fun s p => if p.1 = 0 then s else s + 2 ^ p.2) 0

/-- The core contributions of entering index `c`: (h, tag, a, z) per nonzero exit group. -/
def coreAtW (K : Consts) (O : Op) (lawf : Nat → Nat → Nat → Nat × Nat) (c : Nat) : Option (List (Nat × Nat × Nat × Nat)) :=
  let forced := if O.force ≠ 0 then 1 else 0
  let ws := (weights K O.sites c O.force).take (if support O.sites ≠ 0 then 5 else 1)
  let r := ws.zipIdx.foldl (fun (acc : Nat × Nat × Nat) p =>
    let m := p.2
    let vl := p.1.foldl (fun (x : Nat × Nat) w =>
      let L := lawf w.1 c w.2.1
      (x.1 + w.2.2 * L.1, x.2 + w.2.2 * L.2)) (0, 0)
    let top := c + m + forced
    (acc.1 + cut vl.1 S top O.hi,
     acc.2.1 + (if O.lo ≠ 0 then cut vl.1 S top (min O.hi O.lo) else 0),
     acc.2.2 + vl.2)) (0, 0, 0)
  if r.2.2 ≤ RMASK then
    let all := r.1
    let old := r.2.1
    some ([(0, old), (1, all - old)].flatMap fun tv =>
      (List.range (O.after + 1)).filterMap fun h =>
        let x := (tv.2 >>> (S * h)) % 2 ^ S
        if x = 0 then none
        else
          let fees := (O.slots.zipIdx).map fun s => excluding s.1.1 s.1.2 (if (s.2 : Int) < O.rel then c else h)
          let az := split x fees O.rel O.free O.last
          let sc := 16 ^ (h - O.l) * SC
          some (min h O.l, tv.1, az.1 * sc, az.2 * sc))
  else none

def coreAt (K : Consts) (O : Op) (c : Nat) : Option (List (Nat × Nat × Nat × Nat)) :=
  coreAtW K O (fun d c j => law O.after (O.tabs.getD d []) c j) c

/-- The tail contributions of clipped index `C`: (h, tag, value). -/
def tailAt (O : Op) (C : Nat) : List (Nat × Nat × Nat) :=
  let row := O.tail.getD C []
  if row = [] then [] else
  let p := O.sites.foldl max 0 - UU * min C O.k
  let both := row.reverse.foldl (fun s ma => s * p + ma.2) 0
  let old := both >>> (W * (O.after + 1))
  let total := both % 2 ^ (W * (O.after + 1))
  let cap := O.slots.foldl (fun s x => s * max COST x.1) 1
  let scale := cap * p ^ (row.headD (0, 0)).1
  [(0, old), (1, total - old)].flatMap fun tv =>
    (List.range (O.after + 1)).filterMap fun h =>
      let x := (tv.2 >>> (W * h)) % 2 ^ W
      if scale * x = 0 then none else some (min h O.l, tv.1, scale * x * 16 ^ (h - O.l))

/-- The packed operator, dense: rows `c < k (+1 unless book 0)`, exits `h ≤ l`, six fields. -/
def packedW (K : Consts) (O : Op) (lawf : Nat → Nat → Nat → Nat × Nat) : Option (List (List (List Nat))) := do
  let rows := O.k + (if O.book0 then 0 else 1)
  let cores ← (List.range rows).mapM fun c => if c < O.k then coreAtW K O lawf c else some []
  return (List.range rows).map fun c =>
    let cr := cores.getD c []
    let tr := tailAt O c
    (List.range (O.l + 1)).map fun hh =>
      let f := fun (tag : Nat) (sel : Nat × Nat → Nat) =>
        ((cr.filter fun x => x.1 = hh ∧ x.2.1 = tag).map fun x => sel x.2.2).foldl (· + ·) 0
      let g := fun (tag : Nat) => ((tr.filter fun x => x.1 = hh ∧ x.2.1 = tag).map (·.2.2)).foldl (· + ·) 0
      [f 0 (·.1), f 0 (·.2), g 0, f 1 (·.1), f 1 (·.2), g 1]

def packed (K : Consts) (O : Op) : Option (List (List (List Nat))) :=
  packedW K O fun d c j => law O.after (O.tabs.getD d []) c j

/-- Pre-spread law rows `[d][c][j]`, for a cached shard. -/
abbrev Laws := List (List (List (Nat × Nat)))

def packedL (K : Consts) (O : Op) (R : Laws) : Option (List (List (List Nat))) :=
  packedW K O fun d c j => ((R.getD d []).getD c []).getD j (0, 0)

end Uniform2752InteriorBandPacked
