import RetainCached2752
import RetainRankPrune2752
import RetainMaskWeight2752

namespace RetainPacked2752.RankDispatch
open Alias29 RetainRankAxes2752
set_option autoImplicit false

def code (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : PairLite.Mask) :=
  if PairLite.freeAt u b 0 n v R m = 0 then 0
  else (shortRank u b k n v R m d).toNat

theorem code_eq (b : Nat) (ok : Law b) (u k : Nat) (n : Bool → Nat) (v : Bool)
    (R : Nat) (m d : PairLite.Mask) :
    code u b k n v R m d = directCode u b k n v R m d := by
  rw [code, shortRank_eq _ _ _ _ _ _ _ _ ok, directCode]

def digit (u k E L l m : Nat) (v : Bool) (s : Nat) :=
  let H := fun a : Bool => if a then L else E
  if E+L ≤ 5 then
    digitAt (fun R => code u 7 k H v R (bits l) (bits m)) s
  else
    digitAt (fun R => PairLite.freeAt u 7 k H v R (bits l)) s

theorem digit_eq (ok : Law 7) : digit = maskDigit := by
  funext u k E L l m v s
  simp only [digit, maskDigit, code_eq 7 ok]

def quoteAt (u b k : Nat) (n : Bool → Nat) (R : Nat)
    (i seen a c r out : Bool) (tag : Nat) :=
  let m : PairLite.Mask := fun j =>
    if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : PairLite.Mask := fun j =>
    if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => code u b k n v R m d
  if seen || a || c || r || out then
    if i || a || c || r then
      takeTag 3 tag (2*g true) + takeTag 2 tag (g false-g true)
    else takeTag 0 tag (8*g true) + takeTag 1 tag (4*(g false-g true))
  else 0

def matrixAt (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  let f := fun a c r =>
    quoteAt u b k (fun z => if z then l else e) (2^512) i j a c r h t.val
  if t.val < 2 then f false false false else
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

def laneAt (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  let a := kind u b
  widen (matrixAt (width a) (block a) k e l i j h t) (k+e+l+1)

def readAt (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  withNat k fun x => withNat e fun y => withNat l fun z =>
  openBool i fun a => openBool j fun c =>
  laneAt u b x y z a c h t

def billAt (u b k n : Nat) (i j : Bool) (V : Nat → Nat) (h : Bool) (t : Fin 4) :=
  if n ≤ 5 then
    add (fun e => pay (V e) (readAt u b k e (n-e) i j h t)) (n+1)
  else
    add (fun e => pay (V e) (matrix true u b e (n-e) i j h t.val)) (n+1) *
      stretch b k

def rowAt (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :=
  emit q (w.k+n) w ((den u b)^(q-n) * (16*Alias29.FastRows.radix b)^(q-(w.k+n)))
    (billAt u b w.k n i j V)

def splitAt (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :=
  rowAt u b q n w i j (fun e => V e % 2^590) ++
    RetainBatch2752.scale (2^590) (rowAt u b q n w i j (fun e => V e / 2^590))

abbrev BooksValid := ∀ b, Law b

theorem quoteAt_eq (ok : BooksValid) : quoteAt = directQuote := by
  funext u b k n R i j a c r h t
  simp only [quoteAt, directQuote, code_eq _ (ok _)]

private theorem highOnly (u b k : Nat) (n : Bool → Nat) (R : Nat)
    (i seen a c r out : Bool) (t : Nat) (ht : t < 2) (ha : (a || c || r) = true) :
    directQuote u b k n R i seen a c r out t = 0 := by
  have h : (i || a || c || r) = true := by
    cases a <;> cases c <;> cases r <;> simp_all
  simp only [directQuote, if_pos h, takeTag, if_neg (by omega : ¬ 3 = t),
    if_neg (by omega : ¬ 2 = t), Nat.add_zero, ite_self]

theorem matrixAt_eq (ok : BooksValid) : matrixAt = directMatrix := by
  funext u b k e l i j h t
  simp only [matrixAt, directMatrix, quoteAt_eq ok]
  split
  next ht =>
    have zero (a c r : Bool) (ha : (a || c || r) = true) :=
      highOnly u b k (fun z => if z then l else e) (2^512) i j a c r h t.val ht ha
    simp only [zero true true true rfl, zero true true false rfl, zero true false true rfl,
      zero true false false rfl, zero false true true rfl, zero false true false rfl,
      zero false false true rfl, Nat.zero_add]
  next => rfl

theorem readAt_eq (ok : BooksValid) : readAt = cacheLane := by
  funext u b k e l i j h t
  simp only [readAt, cacheLane, laneAt, directLane, matrixAt_eq ok]

theorem billAt_eq (ok : BooksValid) : billAt = cachedBill := by
  funext u b k n i j V h t
  simp only [billAt, cachedBill, readAt_eq ok]

theorem rowAt_eq (ok : BooksValid) : rowAt = cachedRow := by
  funext u b q n w i j V
  simp only [rowAt, cachedRow, billAt_eq ok]

theorem splitAt_eq (ok : BooksValid) : splitAt = cachedSplit := by
  funext u b q n w i j V
  simp only [splitAt, cachedSplit, rowAt_eq ok]

end RetainPacked2752.RankDispatch
