import RetainMiddle2752

namespace RetainPacked2752.Projected
open RetainBatch2752 Alias29 Alias29.PairLite
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def fast (k E L l m : Nat) (v : Bool) (R : Nat) :=
  let n := fun a : Bool => if a then L else E
  if freeAt 16 7 0 n v R (bits l) = 0 then 0
  else (signed (fun x y z w =>
    let a := calcOrient 7 (bits m) x y z w
    if a = 0 then 0 else a * calcTerm 16 7 k n v R (bits l) x y z w) middle).toNat

theorem fast_eq (k E L l m : Nat) (v : Bool) (R : Nat) :
    fast k E L l m v R =
      directCode 16 7 k (fun a => if a then L else E) v R (bits l) (bits m) := by
  unfold fast
  dsimp only
  rw [← middle_eq, total_eq]
  rfl

end RetainPacked2752.Projected

namespace RetainPacked2752.Projected.Indexed
open Selection RetainBatch2752
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000

abbrev Stamp := (Nat × Nat) × (Nat × Nat)

def evalPair (f : Nat → Nat) :=
  let n := f 1
  (n,f (n+1))

def sample (k E L l m : Nat) : Stamp :=
  (evalPair (fast k E L l m true), evalPair (fast k E L l m false))

structure Book (k E L : Nat) where
  get : Nat → Nat → Stamp
  ok : get = sample k E L

variable {k E L : Nat}

def empty (k E L : Nat) : Book k E L := ⟨sample k E L,rfl⟩

def put (book : Book k E L) (l m : Nat) (x : Stamp)
    (h : sample k E L l m = x) : Book k E L where
  get := fun a b => if a=l ∧ b=m then x else book.get a b
  ok := by
    funext a b
    split
    · rename_i heq
      obtain ⟨rfl,rfl⟩ := heq
      exact h.symm
    · rw [book.ok]

def digit (book : Book k E L) (l m : Nat) (v : Bool) (s : Nat) :=
  if E+L ≤ 5 then
    let x := book.get l m
    let p := if v then x.1 else x.2
    p.2 / (p.1+1)^s % (p.1+1)
  else maskDigit 16 k E L l m v s

theorem digit_eq (book : Book k E L) (l m : Nat) (v : Bool) (s : Nat) :
    digit book l m v s = maskDigit 16 k E L l m v s := by
  unfold digit
  split
  · rename_i h
    cases v <;> simp only [book.ok, sample, evalPair, maskDigit, if_pos h, digitAt, fast_eq]
      <;> rfl
  · rfl

def weight (book : Book k E L) (q l m s : Nat) :=
  let r := pop l
  if s+(q-(k+E+L))+r ≤ q ∧ r*2 ≤ E+L ∧ E+L < 26+r*2 then
    (if 0 < r then 1 else 4) * (digit book l m true s + digit book l m false s)
  else 0

theorem weight_eq (book : Book k E L) (q l m s : Nat) :
    weight book q l m s = maskWeight 16 q k E L l m s := by
  simp only [weight, digit_eq, maskWeight]
def one (book : Book k E L) (q : Nat) (inc fst : Bool) (d : Fin 4) (s m : Nat) : Batch Key :=
  let l := dueWord inc d m
  let a := weight book q l m s
  if m.testBit d.val then
    if fst = false ∨ 0 < pop l then
      if a = 0 then [] else [((d,s,m,pop l),a)]
    else []
  else []

def row (book : Book k E L) (q : Nat) (inc fst : Bool) (d : Fin 4) :=
  concat (fun s => concat (one book q inc fst d s) 16) (k+E+L+1)

def entries (book : Book k E L) (q : Nat) (inc fst : Bool) :=
  let f := row book q inc fst
  ((f 0 ++ f 1) ++ f 2) ++ f 3

theorem one_eq (book : Book k E L) (q : Nat) (inc fst : Bool) (d : Fin 4) (s : Nat) :
    one book q inc fst d s = Selection.one 16 q k E L inc fst d s := by
  funext m
  simp only [one, weight_eq, Selection.one]

theorem entries_eq (book : Book k E L) (q : Nat) (inc fst : Bool) :
    entries book q inc fst = Selection.entries 16 q k E L inc fst := by
  simp only [entries, row, one_eq, Selection.entries, Selection.row]

end RetainPacked2752.Projected.Indexed
