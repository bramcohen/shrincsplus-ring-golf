import RetainRender2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

abbrev Column := Row × Nat

def column (a : Row) (e v : Nat) : Batch Column :=
  if v = 0 then [] else [((a,e),v)]

theorem column_eq (F : Column → Nat) (a : Row) (e v : Nat) :
    value F (column a e v) = v * F (a,e) := by
  by_cases h : v = 0 <;> simp [column, h, value]

def columnsAt (q : Nat) (w : State) (i j : Bool) (M : Vec) (n : Nat) :=
  if w.k+w.x+n ≤ q then
    concat (fun e => column (rowKey q w i j n) e (M (e+(q+1)*(n-e)))) (n+1)
  else []

def columns (q : Nat) (w : State) (i j : Bool) (M : Vec) :=
  concat (columnsAt q w i j M) (q+1)

def regularColumns (u b q : Nat) (x : Output) :=
  columns q x.2 x.1 true (incoming u b q x.2)

def freshColumns (q : Nat) (x : Entry) := columns q x.w false false x.digits

end RetainPacked2752
