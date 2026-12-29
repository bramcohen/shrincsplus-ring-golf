import RetainTerminal2752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option autoImplicit false

abbrev Key := Fin 4 × Nat × Nat × Nat

def one (u q k E L : Nat) (inc fst : Bool) (d : Fin 4) (s m : Nat) : Batch Key :=
  let l := dueWord inc d m
  let a := maskWeight u q k E L l m s
  if m.testBit d.val then
    if fst = false ∨ 0 < pop l then
      if a = 0 then [] else [((d,s,m,pop l),a)]
    else []
  else []

def row (u q k E L : Nat) (inc fst : Bool) (d : Fin 4) :=
  concat (fun s => concat (one u q k E L inc fst d s) 16) (k+E+L+1)

def entries (u q k E L : Nat) (inc fst : Bool) :=
  let f := row u q k E L inc fst
  ((f 0 ++ f 1) ++ f 2) ++ f 3

def quote (C : Cells) (w : State) (E L : Nat) : Key → Nat
  | (d,s,m,r) => C d {w with k := w.k+E+L} s m r

theorem one_eq (u q : Nat) (C : Cells) (w : State) (E L : Nat)
    (inc fst : Bool) (d : Fin 4) (s m : Nat) :
    value (quote C w E L) (one u q w.k E L inc fst d s m) =
      lastMask u q C d inc fst w E L s m := by
  unfold one lastMask
  dsimp only
  split
  · split
    · split <;> simp_all [value, pay, quote]
    · rfl
  · rfl

theorem row_eq (u q : Nat) (C : Cells) (w : State) (E L : Nat)
    (inc fst : Bool) (d : Fin 4) :
    value (quote C w E L) (row u q w.k E L inc fst d) =
      lastRow u q C d inc fst w E L := by
  simp only [row, concat_eq, one_eq, lastRow]

theorem entries_eq (u q : Nat) (C : Cells) (w : State) (E L : Nat)
    (inc fst : Bool) :
    value (quote C w E L) (entries u q w.k E L inc fst) =
      tags (fun d => lastRow u q C d inc fst w E L) := by
  simp only [entries, append_eq, row_eq, tags]

end RetainPacked2752.Selection
